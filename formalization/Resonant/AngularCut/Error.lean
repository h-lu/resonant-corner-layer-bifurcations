module
public import Resonant.AngularCut.Transfer

@[expose] public noncomputable section
namespace Corner.AngularCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}

def error (A B D E : ℝ) (k : ℕ) (h : ℝ) :=
  h + h^2*(D*B*A)^2 + 4*B*A^2 * GroundForm.bound E D h k

lemma error_zero (A B D E : ℝ) (k : ℕ) :
    Tendsto (error A B D E k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold error
  simpa using (ht.add ((ht.pow 2).mul_const ((D*B*A)^2))).add
    ((GroundForm.tiny E D k).const_mul (4*B*A^2))

lemma error_nn {E : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hE : 0 ≤ E) (A D : ℝ) (k : ℕ) :
    0 ≤ error A B D E k h := by
  have hw := zero_le_one.trans (Trial.one_width h)
  unfold error GroundForm.bound
  positivity

lemma transfer_error (H : State v S M h m γ C D f w) (K : Gate F B) (ha : Sizes M h A f w)
    (hm : ModelSmooth M) (hD : Rungs.constant M ≤ D)
    (he : GroundForm.Estimates h d₀ k (Strip.correction S M h)) (hc : |h*M.ρ*B| ≤ 1)
    (hf : Mask F f f') (hw : Mask F w w') (hy : Mask F w' w'') :
    |cross (patch S M h) w'' (f+w) - cross (patch S M h) w' (f'+w')| ≤
      h^2 * (4*B*A^2 * GroundForm.bound d₀ D h k) := by
  have ht := commutator K.toWindow K.bound hm H.hpos.le hD he hy (hf.add hw)
  have hs := (tiny_norm K.toWindow K.one K.bound hc hw).trans
    (mul_le_mul_of_nonneg_left ha.other two_pos.le)
  have hb : 0 ≤ 2*B*h*GroundForm.bound d₀ D h k := by
    have := H.hpos
    have := K.pos
    have := he.pos
    have := zero_le_one.trans (Trial.one_width h)
    unfold GroundForm.bound
    positivity
  rw [mul_assoc _ (Real.sqrt (Rungs.weight M h w'))] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hs ha.full (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hs)) hb).trans_eq ?_)
  ring

lemma kinetic_error (H : State v S M h m γ C D f w) (K : Gate F B) (ha : Sizes M h A f w) :
    (h*M.ρ)^2 * ‖act (deriv F) (J S.A w)‖^2 ≤ h^2*(h^2*(D*B*A)^2) := by
  have ht := (K.toWindow.first.norm_bound K.bound (J S.A w)).trans
    (mul_le_mul_of_nonneg_left ha.small K.pos.le)
  have he := mul_le_mul (mul_le_mul_of_nonneg_left H.length H.hpos.le) ht
    (norm_nonneg _) (mul_pos H.hpos H.size).le
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (mul_pos H.hpos H.valid.rho).le (norm_nonneg _))
    he 2).trans_eq (by ring)

theorem localized (H : State v S M h m γ C D f w) (K : Gate F B) (ha : Sizes M h A f w)
    (hm : ModelSmooth M) (hD : Rungs.constant M ≤ D)
    (he : GroundForm.Estimates h d₀ k (Strip.correction S M h)) (hc : |h*M.ρ*B| ≤ 1)
    (hf : Mask F f f') (hf' : Bottom f') (hw : Mask F w w') (hy : Mask F w' w'') :
    5 * margin S γ * (Real.sqrt (Rungs.weight M h w') / h)^2 ≤
      C^2 / margin S γ * Rungs.weight M h f' + error A B D d₀ k h := by
  have ht := transfer H K hf' hw hy (transfer_error H K ha hm hD he hc hf hw hy)
  rw [div_pow,Real.sq_sqrt (weight_nn ..),← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos H.hpos),error]
  linarith only [ht,kinetic_error H K ha]

end Corner.AngularCut
