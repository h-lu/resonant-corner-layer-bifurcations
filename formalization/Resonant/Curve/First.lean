module
public import Resonant.Curve.Model

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}
variable {U V : Family 2} {W J : Coeff 2} {A : Set (E 2)}

namespace Circuit
variable (H : Circuit d D g ρ)
include H

lemma first (hd : Geometry d) (hD : Label d D) (hW : Expansion v d D U W) :
    ContDiff ℝ ∞ (Function.uncurry (build d g ρ U W).first) ∧
    (∀ z, Function.Periodic ((build d g ρ U W).first z) period) ∧
    ∃ C > 0, ∀ z x, |(build d g ρ U W).first z x| ≤ C*(1+z^2) := by
  obtain ⟨hs,hp⟩ := H.amplitude hd hD
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,fun z x => ?_,?_⟩
  · let F : ℝ × ℝ → E 2 × ℝ := fun q => (g q.2,scale d g q.2 * q.1)
    have hf : ContDiff ℝ ∞ F := (H.smooth.comp contDiff_snd).prodMk
      ((hs.comp contDiff_snd).mul contDiff_fst)
    exact (hW.2.1 1 (g p.2) (H.on hD _) _).comp (f := F) p hf.contDiffAt
  · simp only [build,hp x,H.periodic x]
  obtain ⟨C,hC,hb⟩ := hW.2.2.1 1
  obtain ⟨B,hB,ha⟩ := JetPull.amplitude hs hp
  refine ⟨C*(1+B^2),by positivity,fun z x => ?_⟩
  refine (hb _ (H.on hD x) (scale d g x * z)).trans ?_
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hi := pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
  rw [sq_abs] at hi
  nlinarith [sq_nonneg z,sq_nonneg B,mul_le_mul_of_nonneg_right hi (sq_nonneg z)]

lemma inside (hd : Geometry d) (hD : Label d D) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x,
      d.atR (g x) (h * scale d g x * z) ∈ d.closed := by
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u : JetPull.Slot, |u.1| ≤ 2*Rlog h →
      JetPull.chart d (fun w => g w.1) (scale d g) h u ∈ d.closed := by
    apply Isolate.along (R := JetPull.small)
    · exact Eventually.of_forall fun h => ⟨(0,0,0),by
        rw [abs_zero,Rlog]
        exact mul_nonneg (by norm_num) (sq_nonneg _)⟩
    intro u hu
    have ht : JetPull.Tube JetPull.small u := hu
    have hi := (ht.near (JetPull.Near.self ..)).interior hd hD (H.panel hd hD)
    simpa only [JetPull.small,id,timeH,Real.exp_zero,mul_one] using hi
  filter_upwards [he] with h hh z hz x
  rw [mul_assoc]
  exact hh (z,x,0) hz

end Circuit

end Corner.Curve
