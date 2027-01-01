module
public import Resonant.Strip.Decay

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}


def fZ (M : Cylinder) (h : ℝ) (p : Plane) : ℝ := (valB M h p / M.a p.2)^2
def fX (M : Cylinder) (h : ℝ) (p : Plane) : ℝ :=
  (h*M.ρ*valB M h p / (M.a p.2*valC M h p))^2
def fV (M : Cylinder) (h : ℝ) (p : Plane) : ℝ := (valB M h p)^2 * pot M h p
def linear (S : Scale) (p : Plane) : ℝ := 2*S.L.potential p.1

lemma linear_inside (S : Scale) (h : ℝ) : Inside h (linear S) :=
  ⟨fun _ _ => (contDiff_const.mul (S.L.valid.smooth.comp contDiff_fst)).contDiffAt,
    fun _ _ _ => rfl⟩

namespace Valid

variable (H : Valid M h)
include H

lemma va : Inside h (fun p => M.a p.2) :=
  ⟨fun _ _ => (H.sm.comp contDiff_snd).contDiffAt,fun _ _ => H.per⟩

lemma vb : Inside h (valB M h) := by
  refine ⟨fun p _ => H.valB_smooth.contDiffAt,fun z _ x => ?_⟩
  simp only [valB,radius,H.per x,H.bp _ x]

lemma vc : Inside h (valC M h) := by
  refine ⟨fun _ => H.valC_smooth,fun z _ x => ?_⟩
  simp only [valC,radius,H.per x,H.cp _ x]

lemma vu : Inside h (valU M h) := by
  refine ⟨fun _ => H.valU_smooth,fun z _ x => ?_⟩
  simp only [valU,radius,H.per x,H.up _ x]

lemma drift : Inside h (Strip.drift M) := by
  refine ⟨fun _ _ => H.drift_smooth.contDiffAt,fun z _ x => ?_⟩
  simp only [Strip.drift,H.ap' x,H.per x]

lemma rz : Inside h (rateZ M h) := ⟨fun _ => H.rateZ_smooth,fun z _ => H.rateZ_per z⟩

lemma rx : Inside h (rateX M h) := ⟨fun _ => H.rateX_smooth,fun z _ => H.rateX_per z⟩

lemma iz : Inside h (fZ M h) := (H.vb.div H.va (fun _ _ => (H.pos _).ne')).pow 2

lemma ix : Inside h (fX M h) :=
  (((Inside.const _ _).mul H.vb).div (H.va.mul H.vc)
    (fun p hp => (mul_pos (H.pos _) (H.cpos p hp)).ne')).pow 2

lemma iv : Inside h (fV M h) :=
  (H.vb.pow 2).mul (show Inside h (pot M h) from ⟨H.potDiff,H.potPer⟩)

lemma fZ_pos (hp : InBand h p) : 0 < fZ M h p :=
  sq_pos_of_pos (div_pos (H.bpos _ hp) (H.pos _))

lemma fX_pos (hp : InBand h p) : 0 < fX M h p := sq_pos_of_pos
  (div_pos (mul_pos (mul_pos H.hp H.rho) (H.bpos _ hp)) (mul_pos (H.pos _) (H.cpos _ hp)))

end Valid


end Corner.Strip
