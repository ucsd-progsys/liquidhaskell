codatatype Stream = SCons(head: int, tail: Stream)

greatest predicate streamEq(xs: Stream, ys: Stream)
{
  xs.head == ys.head && streamEq(xs.tail, ys.tail)
}

greatest lemma unequalHeads(xs: Stream)
  ensures streamEq(SCons(0, xs), SCons(1, xs))
{
}
