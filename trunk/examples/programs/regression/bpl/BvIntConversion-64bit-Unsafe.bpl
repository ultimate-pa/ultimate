//#Unsafe
/*
 * Conversions between bit-vectors and integers, bv2nat and (_ nat2bv 64), at 64 bits.
 * The SMT solvers spell them differently (Z3: int2bv, MathSAT: ubv_to_int and to_bv);
 * Ultimate has to send and read them in each solver's spelling.
 * The last assertion fails: after the loop c is 10, not 11.
 *
 * Author: Max Barth (Max.Barth@lmu.de)
 * Date: 2026-12-19
 */

function {:builtin "bv2nat"} toInt(x : bv64) returns (int);
function {:builtin "nat2bv"} {:indices 64} toBv(x : int) returns (bv64);
function {:builtin "bvadd"} add(a : bv64, b : bv64) returns (bv64);

procedure main()
{
  var x : bv64;
  var i, n : int;
  var c : bv64;

  havoc x;
  i := toInt(x);
  assert 0 <= i && i < 18446744073709551616;
  assert toBv(i) == x;
  assert toBv(i + 18446744073709551616) == x;
  assert toBv(-1) == add(toBv(0), toBv(18446744073709551615));
  assert toInt(add(x, 1bv64)) == (i + 1) % 18446744073709551616;
  c := 0bv64;
  n := 0;
  while (n < 10) {
    c := add(c, 1bv64);
    n := n + 1;
  }
  assert toInt(c) == n + 1;
}
