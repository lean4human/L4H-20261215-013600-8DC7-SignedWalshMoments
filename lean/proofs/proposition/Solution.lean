import Target

theorem efw19_cancel {n k : ℕ} (a : Fin k → Finset (Fin n)) (x : Fin n)
    (hx : ∀ j, x ∉ a j) :
    ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card * ∏ j, (-1 : ℤ) ^ (S ∩ a j).card = 0 := by
  classical
  set f : Finset (Fin n) → ℤ :=
    fun S => (-1 : ℤ) ^ S.card * ∏ j, (-1 : ℤ) ^ (S ∩ a j).card with hfdef
  have hf : ∀ T, x ∉ T → f (insert x T) = -f T := by
    intro T hT
    simp only [hfdef, Finset.card_insert_of_notMem hT, Finset.insert_inter_of_notMem (hx _),
      pow_succ]
    ring
  change ∑ S, f S = 0
  refine Finset.sum_involution (fun S _ => if x ∈ S then S.erase x else insert x S) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · intro S _
    by_cases hS : x ∈ S
    · rw [ite_eq_left hS]
      have h := hf (S.erase x) (Finset.notMem_erase x S)
      rw [Finset.insert_erase hS] at h
      rw [h]
      ring
    · rw [ite_eq_right hS, hf S hS]
      ring
  · intro S _ _
    by_cases hS : x ∈ S
    · rw [ite_eq_left hS]
      intro h
      have h' := Finset.notMem_erase x S
      rw [h] at h'
      exact h' hS
    · rw [ite_eq_right hS]
      intro h
      apply hS
      rw [← h]
      exact Finset.mem_insert_self x S
  · intro S _
    by_cases hS : x ∈ S
    · simp only [ite_eq_left hS, Finset.notMem_erase, ite_false, Finset.insert_erase hS]
    · simp only [ite_eq_right hS, Finset.mem_insert_self, ite_true, Finset.erase_insert hS]

theorem wishpool_solution : wishpool_target_prop := by
  intro n k _ _ F hF
  have hW : ∀ S : Finset (Fin n), unnormalizedWalsh F S ^ k =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k => F), ∏ j, (-1 : ℤ) ^ (S ∩ a j).card := by
    intro S
    unfold unnormalizedWalsh
    rw [← Finset.prod_univ_sum (fun _ : Fin k => F) (fun _ A => (-1 : ℤ) ^ (S ∩ A).card),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hW, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Fintype.mem_piFinset] at ha
  have h := hF a ha
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Finset.univ.biUnion a := by
    by_contra hc
    have hU : Finset.univ.biUnion a = Finset.univ := Finset.eq_univ_of_forall fun y => by
      by_contra hy
      exact hc ⟨y, hy⟩
    rw [hU, Finset.card_univ, Fintype.card_fin] at h
    omega
  apply efw19_cancel a x
  intro j hj
  exact hx (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
