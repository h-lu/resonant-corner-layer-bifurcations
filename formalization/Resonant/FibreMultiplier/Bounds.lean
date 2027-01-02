module
public import Resonant.FibreMultiplier.Source
public import Resonant.Strip.Multiplier
public import Resonant.Band.Metric
public import Resonant.Band.Values

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.Strip.Multiplier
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
namespace Valid
variable (H : Valid M h)
include H

lemma axial_nzero_smooth : ContDiff ℝ ∞ (FibreMultiplier.leading M) := by
  exact ((FibreMultiplier.smooth H.toFrame).comp
    (contDiff_const.prodMk contDiff_id)).mul H.nzero_smooth

lemma axial_nzero_per : Function.Periodic (FibreMultiplier.leading M) period := by
  exact (FibreMultiplier.periodic H.toFrame 0).mul H.nzero_per

lemma axial_nzero_in : Inside h (fun p => FibreMultiplier.leading M p.2) :=
  ⟨fun _ _ => (H.axial_nzero_smooth.comp contDiff_snd).contDiffAt,fun _ _ => H.axial_nzero_per⟩

lemma axial_nzero_mul (hf : rapidWave f) : rapidWave (fun z x => (FibreMultiplier.leading M x:ℂ) * f z x) := by
  let d : ℝ → ℂ := fun x => (FibreMultiplier.leading M x:ℂ)
  have hs : ContDiff ℝ ∞ d := Complex.ofRealCLM.contDiff.comp H.axial_nzero_smooth
  have hp : Function.Periodic d period := H.axial_nzero_per.comp Complex.ofReal
  have ht : ContDiff ℝ ∞ (Function.uncurry (angular d)) := hs.comp contDiff_snd
  have hw : rapidWave (f * angular d) :=
    ⟨hf.1.mul ht,fun z => (hf.2.1 z).mul hp,
      fun i j => (bounds hf j).mul (circle_bound hs hp) hf.1 ht i⟩
  rw [mul_comm] at hw
  exact hw

lemma axial_mult_rapid (hf : rapidWave f) : rapidWave (fun z x => (FibreMultiplier.value M h z x:ℂ)*f z x) := by
  let G := fun p => FibreMultiplier.coeff M (radius M h p) p.2 * ((valB M h p)^2 / valU M h p) - FibreMultiplier.leading M p.2
  have hg : Inside h G := ((FibreMultiplier.inside H.toFrame h).mul
    ((H.vb.pow 2).div H.vu (fun _ hp => (H.valU_pos hp).ne'))).sub H.axial_nzero_in
  have he : (fun z x => (FibreMultiplier.value M h z x:ℂ)*f z x) =
      (fun z x => (FibreMultiplier.leading M x:ℂ)*f z x) + asWave (mask M h G) * f := by
    funext z x
    simp only [FibreMultiplier.value,asWave,mask,G,valU,valB,radius,Pi.add_apply,Pi.mul_apply]
    push_cast
    ring
  rw [he]
  exact add_rapid (H.axial_nzero_mul hf) (mul_rapid (hg.masked H).rapid hf)
end Valid
end Corner.Strip

-- Fibre-weighted version of Resonant.Band.Metric
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def axial_src (M : Cylinder) (p : Plane) := FibreMultiplier.base M p * (bval M p ^ 2 / uval M p)
variable (H : Strip.Frame M)
include H

lemma axial_src_smooth : Smooth (axial_src M) := by
  refine ⟨fun t x => by simp only [axial_src,FibreMultiplier.base_per H t x,(b_smooth H).per t x,(u_smooth H).per t x],?_⟩
  filter_upwards [(b_smooth H).reg,(u_smooth H).reg,u_pos H] with t ht hu hv x
  exact (FibreMultiplier.base_smooth H).contDiffAt.mul (((ht x).pow 2).div (hu x) (hv x).ne')
end Corner.Band

-- Fibre-weighted version of Resonant.Band.Values
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma axial_src_zero (M : Cylinder) (x : ℝ) : axial_src M (0,x) = FibreMultiplier.leading M x := by
  simp [axial_src,bval,uval,physical,Frame.zero_b,FibreMultiplier.leading,FibreMultiplier.base,Nzero]

lemma axial_mult_diff (H : Strip.Frame M) :
    (fun q => FibreMultiplier.value M q.h q.p.1 q.p.2 - FibreMultiplier.leading M q.p.2) =O[limit] T := by
  refine (((cutoff H).mul (axial_src_smooth H).change).congr ?_ (g₂ := E) (fun q => one_mul _)).trans et
  intro q
  rw [axial_src_zero,axial_src,b_eq,u_eq,FibreMultiplier.value,valB,valU,radius]
  simp only [FibreMultiplier.base,loc,mul_right_comm q.h q.p.1]
  ring

theorem axial_mult_uniform (hm : ModelSmooth M) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x, |FibreMultiplier.value M h z x - FibreMultiplier.leading M x| ≤ C*rate h := by
  obtain ⟨C,hC,he⟩ := (axial_mult_diff (frame hm)).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [valid hm,freq.mp he.bound] with h hd hr z x
  have hh := rate_pos hd.hp
  by_cases hz : |z| ≤ 2*Rlog h
  · have ht := hr (z,x) hz
    change ‖FibreMultiplier.value M h z x - FibreMultiplier.leading M x‖ ≤ C*‖rate h‖ at ht
    rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hh] at ht
  · simp [FibreMultiplier.value,hd.off (le_of_not_ge hz),mul_pos hC hh |>.le]
end Corner.Band
