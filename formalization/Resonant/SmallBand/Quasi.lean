module
public import Resonant.SmallBand.Combination

@[expose] public noncomputable section
namespace Corner.SmallBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}


open Rungs
variable {A E : ℝ} {w f g : graph S.A} {Q : Problem S} {R : Resolution Q} {N : ℕ}
variable {e y : Meridian.H} {U V : Wave} {d d₁ d₂ : ℝ → ℂ} {F G : Line}

structure Quasi (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) (u : graph S.A) : Prop where
  unit : ‖J S.A u‖ = 1
  residual : ∃ y, ‖y‖ ≤ h^3 ∧ operator S M h m u = dual S y

theorem Triple.choose (H : Triple S M h m) (hd : Valid M h) (x z : ℝ) :
    ∃ (u : graph S.A) (U : Wave), Quasi S M h m u ∧ rapidWave U ∧ Rep (J S.A u) U ∧
      amplitude S U x = 0 ∧ amplitude S U z = 0 := by
  obtain ⟨w,ev,ho,he⟩ := H
  choose V hv hr using fun i => (Orbit.regular (hd.bound S) m).eigen
    (a := ev i) (v₀ := w i) (he i).2
  obtain ⟨c,hc,hx,hz⟩ := two_zeros (amplitude S ∘ V) x z
  refine ⟨∑ i, c i • w i,∑ i, c i • V i,⟨?_,?_⟩,
    sum_rapid _ (fun i _ => smul_rapid (hv i) _),?_,?_,?_⟩
  · rw [map_sum]
    simp only [map_smul]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      ((sum_norm ho c).trans (hc.trans (by norm_num)))
  · refine ⟨_,residual_norm ho hc (fun i => (he i).1),?_⟩
    simp only [map_sum,map_smul,fun i => (he i).2,smul_smul]
  · simp only [map_sum,map_smul]
    exact Rep.sum _ (fun i _ => (hr i).smul _)
  · exact (sum_amplitude S hv c _).trans hx
  exact (sum_amplitude S hv c _).trans hz

lemma Quasi.test (H : Quasi S M h m u) (w : graph S.A) :
    |cross (operator S M h m) w u| ≤ ‖J S.A w‖ * h^3 := by
  obtain ⟨y,hy,he⟩ := H.residual
  rw [GroundBand.cross,he,dual_pair]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))

end Corner.SmallBand
