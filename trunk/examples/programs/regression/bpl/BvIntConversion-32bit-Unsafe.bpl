//#Unsafe
/*
 * Conversions between bit-vectors and integers, bv2nat and (_ nat2bv 32), at 32 bits.
 * The SMT solvers spell them differently (Z3: int2bv, MathSAT: ubv_to_int and to_bv);
 * Ultimate has to send and read them in each solver's spelling.
 * The last assertion fails: after the loop c is 10, not 11.
 *
 * Author: Max Barth (Max.Barth@lmu.de)
 * Date: 2026-12-19
 */

function {:builtin "bv2nat"} toInt(x : bv32) returns (int);
function {:builtin "nat2bv"} {:indices 32} toBv(x : int) returns (bv32);
function {:builtin "bvadd"} add(a : bv32, b : bv32) returns (bv32);

procedure main()
{
  var x : bv32;
  var i, n : int;
  var c : bv32;

  havoc x;
  i := toInt(x);
  assert 0 <= i && i < 4294967296;
  assert toBv(i) == x;
  assert toBv(i + 4294967296) == x;
  assert toBv(-1) == add(toBv(0), toBv(4294967295));
  assert toInt(add(x, 1bv32)) == (i + 1) % 4294967296;
  c := 0bv32;
  n := 0;
  while (n < 10) {
    c := add(c, 1bv32);
    n := n + 1;
  }
  assert toInt(c) == n + 1;
}
