// Please, before you do anything else, add your names here:
// Group:    <Group number>
// Member 1: <Full name 1>: <Student number 1>
// Member 2: <Full name 2>: <Student number 2>

include "assignment.dfy"
 
module Submission refines Assignment {
  // reverses the first k+1 elements of a
  method Flip(a: array<int>, k: int) // k is final index flip
  requires 0 <= k < a.Length
  modifies a
  ensures forall j | 0 <= j <= k :: a[j] == old(a[k - j])
  ensures a[k + 1..] == old(a[k + 1..])
  ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var i := 0;
    while i < k - i
    invariant 0 <= i && 2 * i <= k + 1
    invariant forall j :: 0 <= j <= k && (j < i || k - i < j) ==> a[j] == old(a[k - j])
    invariant forall j :: i <= j <= k - i ==> a[j] == old(a[j])
    invariant a[k + 1..] == old(a[k + 1..])
    invariant multiset(a[..]) == multiset(old(a[..]))
    decreases k - 2 * i
    {
      a[i], a[k - i] := a[k - i], a[i];
      i := i + 1;
    }
  }

  // Index of a maximum of a[0..size).
  method IndexOfMax(a: array<int>, size: int) returns (m: int)
    requires 1 <= size <= a.Length
    ensures 0 <= m < size
    ensures forall i :: 0 <= i < size ==> a[m] >= a[i]
    {
      var i := 1;
      m := 0;
      while i < size
        invariant 1 <= i <= size
        invariant 0 <= m < size
        invariant forall j :: 0 <= j < i ==> a[m] >= a[j]
        decreases size - i
      {
        if a[i] > a[m]
        {
          m := i;
        }
        i := i + 1;
      }
    }
   
  
  @TimeLimit(60)
  method PancakeSort(a: array<int>)
    // postconditions copied from module Assignment
    ensures sorted(a, 0, a.Length)
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var size := a.Length;
    while size > 1 
    invariant 0 <= size <= a.Length
    invariant forall i, j :: 0 <= i < j < a.Length && size <= j ==> a[i] <= a[j]
    invariant multiset(a[..]) == multiset(old(a[..]))
    decreases size
    {
      var m := IndexOfMax(a, size); 
      ghost var maxValue := a[m];
      Flip(a, m);
      assert a[0] == maxValue;
      Flip(a, size - 1); 
      assert a[size - 1] == maxValue;   
      size := size - 1;
    }
  } 
}