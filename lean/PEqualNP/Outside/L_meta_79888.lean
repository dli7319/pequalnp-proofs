import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79888

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [0, 12]⟩,
      ⟨GateOp.or, [5, 7]⟩,
      ⟨GateOp.or, [2, 10]⟩,
      ⟨GateOp.or, [0, 9]⟩,
      ⟨GateOp.or, [11, 15]⟩,
      ⟨GateOp.or, [7, 13]⟩,
      ⟨GateOp.or, [8, 19]⟩,
      ⟨GateOp.and, [14, 20]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.or, [19, 22]⟩,
      ⟨GateOp.or, [1, 21]⟩,
      ⟨GateOp.or, [13, 18]⟩,
      ⟨GateOp.and, [16, 25]⟩,
      ⟨GateOp.or, [24, 26]⟩,
      ⟨GateOp.and, [17, 23]⟩,
      ⟨GateOp.or, [27, 28]⟩,
      ⟨GateOp.or, [24, 29]⟩]
    output := 30 }

theorem monotone2_C : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 12 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 19 := by decide

theorem rep_C : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24954159047 (6 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_79888

theorem PEqualNP.Outside.L_meta_79888 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24954159047 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79888.C, PEqualNP.Outside.L_meta_79888.monotone2_C, PEqualNP.Outside.L_meta_79888.readsBack_C, PEqualNP.Outside.L_meta_79888.size_C, PEqualNP.Outside.L_meta_79888.rep_C⟩
