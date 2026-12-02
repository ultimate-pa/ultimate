#!/usr/bin/env python3

import hashlib
import logging
import os
import shutil
import traceback
from datetime import datetime, timezone
from enum import Enum
from sys import exit
from argparse import ArgumentParser, BooleanOptionalAction
from logging import getLogger, INFO, DEBUG
from pathlib import Path
from json import load as json_safe_load
from yaml import safe_load as yaml_safe_load

logger = getLogger(__name__)


# ----------------------------------------------------------------------------------------------------------------------

class Property(Enum):
    NO_DATA_RACE = ("no-data-race", ["data-race"])
    NO_OVERFLOW = ("no-overflow", ["overflow"])
    TERMINATION = ("termination", ["end"])
    UNREACH_CALL = ("unreach-call", ["reach_error"])
    VALID_MEMCLEANUP = ("valid-memcleanup", ["valid-memcleanup"])
    VALID_MEMSAFETY = ("valid-memsafety", ["valid-free", "valid-deref", "valid-memtrack"])

    def __init__(self, svcomp_name: str, ltl_props: list[str]):
        self.svcomp_name = svcomp_name
        self.ltl_props = ltl_props

    def __str__(self):
        return self.svcomp_name

    @classmethod
    def from_string(cls, value: str):
        for prop in cls:
            if prop.svcomp_name == value:
                return prop
        raise ValueError(f"Unknown property: {value}")

    def matches_path(self, path: Path) -> bool:
        if self.svcomp_name in str(path):
            return True
        return False

    def matches_spec(self, spec: str) -> bool:
        for ltl_prop in self.ltl_props:
            if ltl_prop in spec:
                return True
        return False


class Format(Enum):
    GRAPHML = "graphml"
    YAML = "yml"

    def __init__(self, ext: str):
        self.ext = ext

    def __str__(self) -> str:
        return self.ext

    @classmethod
    def from_string(cls, value: str):
        for fmt in cls:
            if fmt.ext == value:
                return fmt
        raise ValueError(f"Unknown format: {value}")

    def matches_path(self, path: Path) -> bool:
        if path.suffix == f".{self.ext}":
            return True
        return False


# ----------------------------------------------------------------------------------------------------------------------

def benchmark_has_property(benchmark_def: dict, prop: Property) -> bool:
    """
    Check whether a benchmark definition contains the requested property.
    """
    benchmark_props = benchmark_def.get("properties", [])

    for benchmark_prop in benchmark_props:
        benchmark_prop_refs = Path(benchmark_prop.get("property_file", ""))
        if prop.matches_path(benchmark_prop_refs):
            return True

    return False


def benchmark_is_validation_task(benchmark_def: dict) -> bool:
    """
    Check whether a benchmark definition is a validation task that uses an
    already available (hand-crafted) witness instead of one produced by a
    verifier during the competition.
    """
    additional_information = benchmark_def.get("additional_information") or {}

    if additional_information.get("task_type") == "validation":
        return True

    options = benchmark_def.get("options") or {}
    return "witness_input_file" in options


def benchmark_input_file(benchmark_def: dict, benchmark_def_path: Path) -> Path:
    """
    Return the referenced source file.
    """
    benchmark_inp_files = benchmark_def.get("input_files", [])

    if isinstance(benchmark_inp_files, list):
        # Filter out witness files referenced by validation tasks, so that only
        # the actual source files remain.
        program_inp_files = [f for f in benchmark_inp_files if Path(f).suffix != ".yml"]
        assert len(program_inp_files) == 1, f"Benchmark {benchmark_def_path} does not have exactly one input file after filtering witness files: {program_inp_files}"
        benchmark_inp_file = Path(program_inp_files[0])
    else:
        benchmark_inp_file = Path(benchmark_inp_files)

    return (benchmark_def_path.parent / benchmark_inp_file).resolve()


def sha256_file(path: Path) -> str:
    """
    Compute the SHA256 hash of a file.
    """
    algo = hashlib.sha256()

    with path.open("rb") as file:
        while True:
            chunk = file.read(1024 * 1024)
            if not chunk:
                break
            algo.update(chunk)

    return algo.hexdigest()


def parse_creation_time(creation_time: str) -> datetime | None:
    """
    Parse a creation timestamp from a witness lookup entry.
    Returns None if the timestamp cannot be determined.
    """
    if not creation_time:
        return None

    try:
        # Python expects '+00:00' instead of 'Z' as UTC designator
        parsed_time = datetime.fromisoformat(str(creation_time).replace("Z", "+00:00"))
        if parsed_time.tzinfo is None:
            parsed_time = parsed_time.replace(tzinfo=timezone.utc)
        return parsed_time
    except ValueError as e:
        logger.warning("Invalid creation time '%s' in witness lookup entry: %s", creation_time, e)
        return None


def lookup_witness_files(witness_root: Path, witness_lookup: Path, output_root: Path, benchmark_def: Path,
                         input_src: Path, producer: str, prop: Property, fmt: Format) -> dict[Path, tuple[Path, datetime | None]]:
    """
    Search for matching witnesses in lookup mapping.
    Returns a copy table mapping each destination file to its source file and creation time.
    """
    witness_copy_table = {}

    with witness_lookup.open("r", encoding="utf-8") as mappings_file:
        witness_mappings = json_safe_load(mappings_file)

        for witness_mapping in witness_mappings:
            # Check if producer tool matches referenced witness
            if not witness_mapping.get("producer", "").startswith(producer):
                continue

            # Check if specification matches referenced witness
            if not prop.matches_spec(witness_mapping.get("specification", "")):
                continue

            # Check if input file matches referenced witness
            input_src_name = input_src.name
            witness_prg_filename = Path(witness_mapping.get("programfile", "")).name
            if not input_src_name in str(witness_prg_filename):
                continue

            # Check if witness format matches referenced witness
            witness_src_path_rel = Path(witness_mapping.get("witness-file", ""))
            if not fmt.matches_path(witness_src_path_rel):
                continue

            # Compute witness filenames for extraction
            witness_src_path_abs = (witness_root / witness_src_path_rel).resolve()
            witness_dst_path_abs = (output_root / benchmark_def.name / f"witness.{fmt}").resolve()

            # Detect conflicting witnesses and keep the newest one
            witness_creation_time = parse_creation_time(witness_mapping.get("creationtime", ""))
            if witness_dst_path_abs in witness_copy_table:
                existing_src_path_abs, existing_creation_time = witness_copy_table[witness_dst_path_abs]
                if existing_src_path_abs == witness_src_path_abs:
                    continue

                if witness_creation_time is not None and (
                        existing_creation_time is None or existing_creation_time < witness_creation_time):
                    kept_src_path_abs = witness_src_path_abs
                    kept_creation_time = witness_creation_time
                else:
                    kept_src_path_abs = existing_src_path_abs
                    kept_creation_time = existing_creation_time

                logger.warning("Multiple witnesses for %s match destination %s, keeping newest %s",
                               input_src, witness_dst_path_abs, kept_src_path_abs)
                witness_copy_table[witness_dst_path_abs] = (kept_src_path_abs, kept_creation_time)
                continue

            # Store copy filename for extraction
            witness_copy_table[witness_dst_path_abs] = (witness_src_path_abs, witness_creation_time)

    return witness_copy_table


def copy_witness_files(copy_table: dict[Path, tuple[Path, datetime | None]]):
    """
    Copy witnesses using copy table.
    """
    for witness_dst_path, (witness_src_path, _) in copy_table.items():
        logger.debug("Copy witness %s to output %s", witness_src_path, witness_dst_path)
        witness_dst_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(witness_src_path, witness_dst_path)


def check_dir_exists_or_abort(path: Path) -> None:
    """
    Check if directory exists (and abort if not).
    """
    if not path.exists() or not path.is_dir():
        logger.error("Path '%s' is not an existing directory", path)
        exit(os.EX_OSFILE)


# ----------------------------------------------------------------------------------------------------------------------

def main():
    parser = ArgumentParser()

    parser.add_argument(
        "-d",
        "--debug",
        action=BooleanOptionalAction,
        help="Enable verbose logging",
    )

    parser.add_argument(
        "benchmark",
        type=Path,
        help="SV-COMP benchmark directory",
    )

    parser.add_argument(
        "archive",
        type=Path,
        help="SV-COMP witness archive directory",
    )

    parser.add_argument(
        "-p",
        "--property",
        required=True,
        type=Property.from_string,
        choices=list(Property),
        help="Property (e.g. unreach-call)",
    )

    parser.add_argument(
        "-f",
        "--format",
        required=True,
        type=Format.from_string,
        choices=list(Format),
        help="Witness format",
    )

    parser.add_argument(
        "-t",
        "--tool",
        required=True,
        help="Witness producer (e.g. Automizer, CPAchecker, etc.)",
    )

    parser.add_argument(
        "output",
        type=Path,
        help="SV-COMP witness output directory",
    )

    args = parser.parse_args()

    if args.debug:
        logging.basicConfig(level=DEBUG)
    else:
        logging.basicConfig(level=INFO)

    selected = 0
    copied = 0

    dir_witness_root = args.archive
    dir_witness_info = dir_witness_root / "witnessListByProgramHashJSON"
    check_dir_exists_or_abort(dir_witness_info)

    dir_benchmark_root = args.benchmark
    dir_benchmark_c = dir_benchmark_root / "c"
    check_dir_exists_or_abort(dir_benchmark_c)

    dir_output_root = args.output
    check_dir_exists_or_abort(dir_output_root)

    for benchmark_def_path in dir_benchmark_c.rglob("*.yml"):
        try:
            with benchmark_def_path.open("r", encoding="utf-8") as benchmark_def_file:
                benchmark_def = yaml_safe_load(benchmark_def_file)

                # Skip files that are no benchmark definitions, e.g. hand-crafted
                # witness files that are parsed as a list of verification entries.
                if not isinstance(benchmark_def, dict):
                    logger.debug("Skipping %s: no benchmark definition", benchmark_def_path)
                    continue

                # Ignore validation tasks that use hand-crafted witnesses
                if benchmark_is_validation_task(benchmark_def):
                    logger.debug("Benchmark is a validation task and will be skipped: %s", benchmark_def_path)
                    continue

                # Filter benchmark according to given property
                if not benchmark_has_property(benchmark_def, args.property):
                    logger.debug("Benchmark %s does not match property %s", benchmark_def_path, args.property)
                    continue

                selected += 1

                # Resolve source file of benchmark
                benchmark_inp_path = benchmark_input_file(benchmark_def, benchmark_def_path)
                if not benchmark_inp_path.exists():
                    logger.error("Missing input file %s in benchmark %s", benchmark_inp_path, benchmark_def_path)
                    continue

                # Compute source file hash
                benchmark_inp_hash = sha256_file(benchmark_inp_path)

                # Resolve witness lookup mapping file
                witness_inf_path = dir_witness_info / f"{benchmark_inp_hash}.json"
                if not witness_inf_path.exists():
                    logger.warning("No witness found for input file %s", benchmark_inp_path)
                    continue

                logger.debug("%s", benchmark_inp_path)
                logger.debug("  SHA256 : %s", benchmark_inp_hash)
                logger.debug("  Lookup : %s", witness_inf_path)

                # Lookup witness files from lookup mapping
                copy_table = lookup_witness_files(dir_witness_root, witness_inf_path, dir_output_root,
                                                  benchmark_def_path, benchmark_inp_path, args.tool, args.property,
                                                  args.format)

                # Copy witness files to output directory
                copy_witness_files(copy_table)

                copied += len(copy_table)

        except Exception as e:
            logger.warning("%s: %s", benchmark_def_file, e)
            traceback.print_exc()

    logger.info("Benchmarks selected: %d", selected)
    logger.info("Witnesses copied   : %d", copied)


# ----------------------------------------------------------------------------------------------------------------------

if __name__ == "__main__":
    main()
