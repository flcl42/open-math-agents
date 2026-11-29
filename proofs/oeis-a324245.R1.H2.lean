import OMAReductions.R_oeis_a324245_R1

-- Credit: @flcl42
-- On each progression the selected iterate is affine in the quotient.

open OMA.S_oeis_a324245

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a324245_R1.H2 := by
  intro n hn h
  by_cases he : n % 2 = 0
  · refine ⟨1, by decide, ?_⟩
    simp only [Function.iterate_one, a]
    split_ifs <;> omega
  have cases :
      n = 8*(n/8)+1 ∨ n = 16*(n/16)+11 ∨
      n = 32*(n/32)+5 ∨ n = 32*(n/32)+21 ∨ n = 32*(n/32)+7 ∨
      n = 64*(n/64)+3 ∨ n = 64*(n/64)+29 := by
    have hr := Nat.mod_lt n (by decide : 0 < 64)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  clear h hn he
  rcases cases with h | h | h | h | h | h | h
  all_goals
    generalize n / _ = q at h
    subst n
  on_goal 1 =>
    refine ⟨2, by decide, ?_⟩
    change a (a _) < _
  on_goal 2 =>
    refine ⟨3, by decide, ?_⟩
    change a (a (a _)) < _
  on_goal 3 =>
    refine ⟨3, by decide, ?_⟩
    change a (a (a _)) < _
  on_goal 4 =>
    refine ⟨3, by decide, ?_⟩
    change a (a (a _)) < _
  on_goal 5 =>
    refine ⟨4, by decide, ?_⟩
    change a (a (a (a _))) < _
  on_goal 6 =>
    refine ⟨4, by decide, ?_⟩
    change a (a (a (a _))) < _
  on_goal 7 =>
    refine ⟨4, by decide, ?_⟩
    change a (a (a (a _))) < _
  all_goals
    simp only [a]
    repeat' first | omega | split
