module
public import Resonant.Zoom.NearSurface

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

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



open Decay
variable {V : Line}

lemma fast_null (hv : Matched V) (hs : ContDiff ℝ 2 W) (hb : ∀ t, |W t| ≤ 1)
    (he : ∀ t, Corner.A V W t = 0) : Fast W := by
  refine fast_forced hs ⟨1,one_pos,hb⟩ (P := fun t => 2*V t) (f := 0) ?_
    (hv.tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)) ?_
  · intro t
    have hh := he t
    simp only [Corner.A,iteratedDeriv_succ,iteratedDeriv_zero] at hh
    simp only [Pi.zero_apply,sub_zero]
    linarith
  · intro b _
    exact ⟨1,one_pos,Eventually.of_forall fun t => by simp; positivity⟩

lemma bounded_null (hv : Matched V) (hn : ¬ ∃ z, LineMode V 0 z) (hs : ContDiff ℝ 2 W)
    (hb : ∀ t, |W t| ≤ 1) (he : ∀ t, Corner.A V W t = 0) : W = 0 := by
  have he' : Exponential W := by
    refine ⟨fast_null hv hs hb he,fast_null hv (hs.comp (contDiff_id.neg)) (fun t => hb (-t)) ?_⟩
    intro t
    exact (A_reflect hv.even W t).trans (he (-t))
  by_contra h
  obtain ⟨c,_,hc⟩ := normalized_mode hs (memLp_two_iff_integrable_sq
    hs.continuous.aestronglyMeasurable |>.mp (he'.mem hs.continuous))
      (V := V) (b := 0) (fun t => by rw [he,zero_mul]) h
  exact hn ⟨_,hc⟩

lemma normal_null (hd : Geometry d) (hv : Calibrated v) (hD : Label d D') (hy : y ∈ d.surface)
    (hs : ContDiff ℝ 2 W) (hb : ∀ t, |W t| ≤ 1)
    (he : ∀ t, iteratedDeriv 2 W t = 2*W₀ v d D' y t * W t) : W = 0 := by
  let V := if y ∈ D' then v.lower else v.upper
  have hn : Matched V ∧ ¬ ∃ z, LineMode V 0 z := by
    dsimp only [V]
    split
    · exact ⟨hv.lower,by simpa using hv.no_zero⟩
    · obtain ⟨b,hb,hb'⟩ := hv.laws.2.2.2.2.2.1
      exact ⟨hv.upper,fun ⟨_,hh⟩ => hb.not_ge (hb'.2 _ _ hh)⟩
  let r := d.κ y ^ (1/3:ℝ)
  obtain ⟨hr,h₂,_⟩ := root_laws (hd.positive _ hy)
  have hr' : r ≠ 0 := hr.ne'
  have hz : (fun t => W (r⁻¹*t)) = 0 := by
    refine bounded_null hn.1 hn.2 (hs.comp (contDiff_const.mul contDiff_id))
      (fun _ => hb _) (fun t => ?_)
    rw [Corner.A,iteratedDeriv_comp_const_mul hs]
    dsimp only
    rw [he,W_value hd hD hy,← h₂]
    change -(r⁻¹^2*(2*(r^2*V (r*(r⁻¹*t)))*W (r⁻¹*t))) + 2*V t*W (r⁻¹*t) = 0
    rw [mul_inv_cancel_left₀ hr']
    field_simp
    ring
  funext t
  simpa only [inv_mul_cancel_left₀ hr',Pi.zero_apply] using congrFun hz (r*t)


end Corner.Zoom

