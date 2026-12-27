// Executable demonstration of the statements of Curves.StepanovBound (A) and
// Curves.SquareValues (B, C). It evaluates the inequalities on examples; it is not a proof.
//
// Run with scala-cli:   scala-cli run StepanovCounts.scala
// or with scalac:       scalac StepanovCounts.scala && scala StepanovCounts
//
// f(x) = x^3 + x + 1 over Z/q: monic, degree d = 3 (odd, hence NonSquare).

object StepanovCounts {
  val coeffs: List[Int] = List(1, 1, 0, 1) // constant term first
  val d: Int = coeffs.length - 1

  def isPrime(n: Int): Boolean = n >= 2 && (2 to math.sqrt(n.toDouble).toInt).forall(n % _ != 0)

  def powMod(b: Long, e: Long, q: Long): Long =
    if (e == 0) 1L % q
    else { val h = powMod(b * b % q, e / 2, q); if (e % 2 == 1) h * b % q else h }

  def f(x: Long, q: Long): Long = coeffs.foldRight(0L)((c, acc) => (acc * x + c) % q)

  /** N(c) = #{x in Z/q : f(x) != 0 and f(x)^E = c}, c given as 1 or q - 1. */
  def count(q: Int, c: Long): Int = {
    val e = (q - 1) / 2
    (0 until q).count { x => val y = f(x, q); y != 0 && powMod(y, e, q) == c }
  }

  /** Hypotheses of theorem A for given L, K, M. */
  def hypothesesA(q: Int, l: Int, k: Int, m: Int): Boolean = {
    val e = (q - 1) / 2
    1 <= l && 1 <= k && m <= e && m * (m * d + k + l) < 2 * l * k && 2 * math.max(k - 1, 0) + d < q
  }

  def main(args: Array[String]): Unit = {
    val d3 = 4 * d * d * d + 10 * d * d + 12 * d + 4
    println(s"f = x^3 + x + 1, d = $d, threshold 4d^3+10d^2+12d+4 = $d3")
    println("A uses L = d+2, M = 2d+2, K = E+1-d.  Bound A: M*N(c) <= (L-1)q + E*d + K.")
    println("B/C: (d+1)q <= 4(d+1)N + 4d^2+d+1, checked only when threshold <= q.")
    println()
    println(f"${"q"}%5s ${"N(1)"}%6s ${"N(-1)"}%6s ${"hypA"}%5s ${"A:M*N1"}%7s ${"A:M*N-1"}%8s ${"A rhs"}%7s ${"A ok"}%5s ${"thr"}%4s ${"B/C lhs"}%8s ${"B rhs"}%7s ${"C rhs"}%7s ${"B,C ok"}%7s")
    for (q <- List(7, 11, 31, 61, 101, 163, 239, 241, 499, 1009, 2003) if isPrime(q)) {
      val e = (q - 1) / 2
      val n1 = count(q, 1)
      val nm = count(q, q - 1)
      val l = d + 2; val m = 2 * d + 2; val k = e + 1 - d
      val hyp = k >= 1 && hypothesesA(q, l, k, m)
      val rhsA = (l - 1) * q + e * d + k
      val aOk = if (hyp) (m * n1 <= rhsA && m * nm <= rhsA).toString else "n/a"
      val thr = d3 <= q
      val lhs = (d + 1) * q
      val rb = 4 * (d + 1) * n1 + 4 * d * d + d + 1
      val rc = 4 * (d + 1) * nm + 4 * d * d + d + 1
      val bcOk = if (thr) (lhs <= rb && lhs <= rc).toString else "n/a"
      println(f"$q%5d $n1%6d $nm%6d ${hyp}%5s ${m * n1}%7d ${m * nm}%8d ${rhsA}%7d ${aOk}%5s ${thr}%4s $lhs%8d $rb%7d $rc%7d ${bcOk}%7s")
    }
  }
}
