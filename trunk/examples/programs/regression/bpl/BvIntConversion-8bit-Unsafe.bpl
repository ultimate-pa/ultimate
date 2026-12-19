//#Unsafe
/*
 * Conversions between bit-vectors and integers, bv2nat and (_ nat2bv 8), at 8 bits.
 * The SMT solvers spell them differently (Z3: int2bv, MathSAT: ubv_to_int and to_bv);
 * Ultimate has to send and read them in each solver's spelling.
 * The last assertion fails: after the loop c is 10, not 11.
 *
 * Author: Max Barth (Max.Barth@lmu.de)
 * Date: 2026-12-19
 */

function {:builtin "bv2nat"} toInt(x : bv8) returns (int);
function {:builtin "nat2bv"} {:indices 8} toBv(x : int) returns (bv8);
function {:builtin "bvadd"} add(a : bv8, b : bv8) returns (bv8);

procedure main()
{
  var x : bv8;
  var i, n : int;
  var c : bv8;

  havoc x;
  i := toInt(x);
  assert 0 <= i && i < 256;
  assert toBv(i) == x;
  assert toBv(i + 256) == x;
  assert toBv(-1) == add(toBv(0), toBv(255));
  assert toInt(add(x, 1bv8)) == (i + 1) % 256;
  c := 0bv8;
  n := 0;
  while (n < 10) {
    c := add(c, 1bv8);
    n := n + 1;
  }
  assert toInt(c) == n + 1;
}
