module
public import Resonant.GroundSlice.Polar

@[expose] public noncomputable section
namespace Corner.GroundSlice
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

lemma real_add_sq (e₁ e₂ : Meridian.H) :
    ‖e₁+e₂‖^2 = ‖e₁‖^2 + 2*(⟪e₁,e₂⟫_ℂ).re + ‖e₂‖^2 := norm_add_sq (𝕜 := ℂ) _ _

lemma Bottom.central_test (hg : Bottom g) (hf : Bottom f) (H : Ground v S γ)
    (M : Cylinder) (h : ℝ) :
    cross (Strip.central S M h) g f =
      -v.a * (⟪J S.A g,J S.A f⟫_ℂ).re + (h*M.ρ)^2 * (⟪X S.A g,X S.A f⟫_ℂ).re := by
  have he := (hg.add hf).energy_eq H M h
  rw [expand (symmetric_central _ _ _),cross_eq (symmetric_central _ _ _),
    hg.energy_eq H,hf.energy_eq H] at he
  simp only [Rayleigh.mass,angularEnergy,map_add,real_add_sq] at he
  linarith only [he]

lemma pure_parts (hd : Circular d) (hg : Rep (J S.A g) (pureWave S d))
    (hf : Rep (J S.A f) (pureWave S d₁)) :
    ⟪X S.A g,X S.A f⟫_ℂ =
      -(∫ x in (0:ℝ)..period, star (deriv (deriv d) x) * d₁ x) := by
  have he := (weak_graph f (rapid S hd.first)).2
  rw [← (pure_x hd hg).val,show dx (pureWave S (deriv d)) = pureWave S (deriv (deriv d))
    from Carrier.tensor_x _ hd.first,← (represents S hd.first.first).val,
    pure_pair (represents S hd.first.first) hf] at he
  exact eq_neg_of_add_eq_zero_left (add_comm .. |>.trans he)

lemma weak (H : Ground v S γ) (hw : Rest w)
    (hf : Rep (J S.A f) (pureWave S d₁))
    (hd : Circular d) (hg : Rep (J S.A g) (pureWave S d))
    (M : Cylinder) (h : ℝ) (m : ℕ) :
    cross (operator S M h m) g (f+w) =
      cross (patch S M h) g (f+w) -
      SmallBand.offset v h m * (⟪J S.A g,J S.A f⟫_ℂ).re -
      (h*M.ρ)^2 * (∫ x in (0:ℝ)..period, star (deriv (deriv d) x) * d₁ x).re := by
  have hc := (bottom hg).central_test (bottom hf) H M h
  rw [pure_parts hd hg hf,Complex.neg_re] at hc
  have hz := (cross_eq (symmetric_central S M h) g w).trans
    ((bottom hg).central_zero hw H M h)
  have hm : (⟪J S.A g,J S.A w⟫_ℂ).re = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ),Complex.conj_re,(bottom hg).mass_zero hw H M]
  simp only [GroundBand.cross,operator,plus_pair,add_apply,Complex.add_re,
    map_add,inner_add_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,hm,SmallBand.offset] at hc hz ⊢
  linarith only [hc,hz]

end Corner.GroundSlice
