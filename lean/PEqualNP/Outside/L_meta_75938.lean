import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75938

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.and, [9, 14]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.or, [1, 16]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [11, 18]⟩,
      ⟨GateOp.and, [17, 19]⟩,
      ⟨GateOp.or, [2, 13]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.and, [21, 22]⟩,
      ⟨GateOp.or, [15, 20]⟩,
      ⟨GateOp.or, [23, 24]⟩]
    output := 25 }

theorem basis : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : ReadsBack 12 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem sz : C.size ≤ 14 := by decide

theorem rep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34645326370 (6 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75938

theorem PEqualNP.Outside.L_meta_75938 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34645326370 (6 * i.val + j.val)) C)) := by
  intro h
  exact h ⟨PEqualNP.Outside.L_meta_75938.C, PEqualNP.Outside.L_meta_75938.basis, PEqualNP.Outside.L_meta_75938.back, PEqualNP.Outside.L_meta_75938.sz, PEqualNP.Outside.L_meta_75938.rep⟩
