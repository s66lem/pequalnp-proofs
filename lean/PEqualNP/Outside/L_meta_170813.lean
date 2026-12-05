import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170813_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170813_aux

theorem PEqualNP.Outside.L_meta_170813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430891173694668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170813_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170813_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
