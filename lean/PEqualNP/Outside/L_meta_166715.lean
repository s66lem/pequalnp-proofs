import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166715_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166715_aux

theorem PEqualNP.Outside.L_meta_166715 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744043644715008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166715_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166715_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
