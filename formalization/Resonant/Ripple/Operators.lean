module
public import Resonant.Ripple.Uniform

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}


lemma smul_z (hf : rapidWave f) (α : ℂ) : dz (α • f) = α • dz f :=
  funext fun z => funext fun x => ((has_dz hf z x).const_mul α).deriv

lemma smul_x (hf : rapidWave f) (α : ℂ) : dx (α • f) = α • dx f :=
  funext fun z => funext fun x => ((has_dx hf z x).const_mul α).deriv

lemma add_z (hf : rapidWave f) (hg : rapidWave g) : dz (f+g) = dz f + dz g :=
  funext fun z => funext fun x => ((has_dz hf z x).add (has_dz hg z x)).deriv

lemma add_x (hf : rapidWave f) (hg : rapidWave g) : dx (f+g) = dx f + dx g :=
  funext fun z => funext fun x => ((has_dx hf z x).add (has_dx hg z x)).deriv

lemma tint (hf : rapidWave f) (hl : Circular l) : rapidWave (f * angular l) := by
  have hw : ContDiff ℝ ∞ (Function.uncurry (angular l)) := hl.smooth.comp contDiff_snd
  exact ⟨hf.1.mul hw,fun z => (hf.2.1 z).mul hl.per,
    fun i j => (bounds hf j).mul (circle_bound hl.smooth hl.per) hf.1 hw i⟩

namespace FiniteWaves

lemma normal (hf : FiniteWaves F) : FiniteWaves (fun y => dz (F y)) := by
  induction hf with
  | fixed h => exact fixed (dz_rapid h)
  | add a b i k =>
    simp_rw [add_z (a.rapid _) (b.rapid _)]
    exact i.add k
  | scale h a i =>
    simp_rw [smul_z (a.rapid _)]
    exact scale h i

lemma angle (hf : FiniteWaves F) : FiniteWaves (fun y => dx (F y)) := by
  induction hf with
  | fixed h => exact fixed (dx_rapid h)
  | add a b i k =>
    simp_rw [add_x (a.rapid _) (b.rapid _)]
    exact i.add k
  | scale h a i =>
    simp_rw [smul_x (a.rapid _)]
    exact scale h i

lemma color (hf : FiniteWaves F) (hl : Circular l) :
    FiniteWaves (fun y => F y * angular l) := by
  induction hf with
  | fixed h => exact fixed (tint h hl)
  | add _ _ i k =>
    simp_rw [add_mul]
    exact i.add k
  | scale h _ i =>
    simp_rw [smul_mul_assoc]
    exact scale h i

lemma phase_bound (hf : FiniteWaves F) {a₀ : ι → ℝ → ℂ} (hl : ∀ y x, ‖a₀ y x‖ = 1) :
    ∃ C > 0, ∀ y, Flux.Major (F y * angular (a₀ y)) C := by
  obtain ⟨C,hC,h⟩ := hf.bound 2
  exact ⟨C,hC,fun y z x => by simpa only [Pi.mul_apply,angular,norm_mul,hl,mul_one] using h y z x⟩

end FiniteWaves


end Corner.Ripple
