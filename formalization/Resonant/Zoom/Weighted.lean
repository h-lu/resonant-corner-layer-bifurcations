module
public import Resonant.Zoom.Powers

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {D' : Set (E N)} {R : Family N}



namespace Tight
variable (H : Tight l d R s h A) (W : Window l d a h) (hR : Reference v d D' R)

include H W hR

lemma potential (L : ℝ) :
    ∃ m > 0, ∃ C > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ L →
      m*wt d a h i - C ≤ state d a h A i x + state d a h (R ∘ h) i x := by
  obtain ⟨m,hm,C,hC,hZ⟩ := hR.2.2.1
  obtain ⟨K,hK,hk⟩ := W.change L
  refine ⟨m,hm,C+m*K+1,by positivity,?_⟩
  filter_upwards [W.inside L,W.pos,H.coarse,H.small.eventually hZ,hk] with i hi hh he hz hk x hx
  let z := a i + h i • x
  have hcl : z ∈ d.closed := subset_closure (hi x hx)
  have h1 := (hz z hcl).1
  have h2 := (abs_le.mp (he _ hcl)).1
  have h3 := mul_le_mul_of_nonneg_left (hk x hx) hm.le
  have h4 : -(1:ℝ) ≤ (A i z - R (h i) z)/h i := by
    rw [le_div_iff₀ hh,neg_one_mul]
    exact h2
  have heq : state d a h A i x + state d a h (R ∘ h) i x =
      Z d R (h i) z + (A i z-R (h i) z)/h i := by
    simp only [state,sample,zoom,Function.comp_apply,Pi.sub_apply,z,Z]
    ring
  rw [heq]
  change m * weight d (h i) (a i) - _ ≤ _
  change m * weight d (h i) (a i) ≤ m * (weight d (h i) z + K) at h3
  linarith

lemma improved (hc : Moderate l h c) (hb : Bdd l (sample a h c (error R A h))) :
    Bdd l (sample a h (fun i => c i * wt d a h i) (error R A h)) := by
  intro L
  let u := sample a h c (error R A h)
  obtain ⟨m,hm,D,hD,hp⟩ := H.potential W hR (L+1)
  obtain ⟨C,hC,hb⟩ := hb (L+1)
  have hf : SmallJets l d (fun i => c i*h i) (residual d R ∘ h) := by
    simpa only [one_pow,mul_one] using hc.force H.small hR.2.1 (t := fun _ => 1)
      (Eventually.of_forall fun _ => ⟨one_pos,le_rfl⟩)
  refine ⟨(C*(2*N)+(D*C+1))/m,by positivity,?_⟩
  filter_upwards [hb,hp,W.pos,W.inside (L+1),H.solves,H.small.eventually (smoothN hR.1),
    hf.2 0 1 one_pos] with i hi hp hh hw hu hr he x hx
  have ht : 0 < wt d a h i := zero_lt_one.trans_le (weight_ge d _ hh)
  have hv : m * wt d a h i * |u i x| ≤ C*(2*N)+(D*C+1) := by
    apply unit_gain hC (mul_pos hm ht) (by positivity)
    intro z hz
    have hx' := (norm_add_le x z).trans (add_le_add hx hz)
    have hin := hw _ hx'
    have hf := Nonlinear.sub_classical hu.2.1 hr.1
    refine ⟨contDiffAt_const.mul ((hf.1 _ (subset_closure hin)).comp
      (f := fun q => a i+h i • q) (x+z) (by fun_prop)),hi _ hx',?_⟩
    intro e he' he0
    have hr' := he _ (subset_closure hin)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,← abs_mul,Function.comp_apply] at hr'
    have h1 := (abs_le.mp (show
        |e*(c i*h i*residual d R (h i) (a i+h i • (x+z)))| ≤ 1 by
      rw [abs_mul,he',one_mul]; exact hr')).1
    have h2 := mul_le_mul_of_nonneg_right (hp _ hx') he0.le
    have h3 : e * u i (x+z) ≤ C :=
      (le_abs_self _).trans (by rw [abs_mul,he',one_mul]; exact hi _ hx')
    have h4 := error_lap (c := c) (t := fun _ => 1) W.geom (one_mul _).symm hu hr.1 hin
    simp only [scaled,one_div,one_mul,one_pow,mul_one] at h4
    change Lap (u i) (x+z) =
      (state d a h A i (x+z) + state d a h (R ∘ h) i (x+z))*u i (x+z) + _ at h4
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left h3 hD.le]
  have heq : sample a h (fun i => c i * wt d a h i) (error R A h) i x =
      wt d a h i * u i x := by unfold u sample; ring
  rw [heq,abs_mul,abs_of_pos ht,le_div_iff₀ hm,mul_comm,← mul_assoc]
  exact hv

end Tight


end Corner.Zoom

