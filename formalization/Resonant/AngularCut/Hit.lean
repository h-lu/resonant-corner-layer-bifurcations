module
public import Resonant.AngularCut.Central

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

def extra (F : Line) (u : graph S.A) (i : Axis) :=
  if i = 2 then act (deriv F) (J S.A u) else 0

def hit (R : Strip.Field) (F : Line) (i j : Axis) (u w : graph S.A) :=
  (⟪extra F u i,mult R (slot S j w)⟫_ℂ).re

lemma turn (hR : Good R) (e₁ e₂ : Meridian.H) :
    (⟪e₁,mult R e₂⟫_ℂ).re = (⟪e₂,mult R e₁⟫_ℂ).re := by
  rw [← hR.symm,← inner_conj_symm (𝕜 := ℂ) (mult R e₁) e₂,Complex.conj_re]

lemma commute (H : Window F) (hR : Good R) (hu : Mask F u u') (hw : Mask F w w') (i j : Axis) :
    cross (entry S R i j) u' w - cross (entry S R i j) u w' =
      hit R F i j u w - hit R F j i w u := by
  have ha : slot S i u' = act F (slot S i u) + extra F u i := hu.slot_eq i
  have hb : slot S j w' = act F (slot S j w) + extra F w j := hw.slot_eq j
  rw [GroundBand.cross,GroundBand.cross,entry_pair,entry_pair,ha,hb,inner_add_left,
    H.move,H.commutes hR,map_add,inner_add_right,Complex.add_re,Complex.add_re,
    turn hR (slot S i u) (extra F w j)]
  unfold hit
  ring

lemma hit_bound (H : Window F) (hb : ∀ x, |deriv F x| ≤ B)
    (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ c) (hD : Rungs.constant M ≤ D)
    (hR : Good R) (hr : ∀ p, |R p| ≤ GroundForm.scale h c i j) (u w : graph S.A) :
    |hit R F i j u w| ≤ B*h*c*D^2 * Real.sqrt (Rungs.weight M h u) *
      Real.sqrt (Rungs.weight M h w) := by
  have hB := (abs_nonneg _).trans (hb 0)
  by_cases hi : i = 2
  · subst i
    rw [hit,extra,ite_eq_left rfl]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
    refine (mul_le_mul (H.first.norm_bound hb _) (FlatForm.mult_bound hR hr _)
      (norm_nonneg _) (by positivity)).trans ?_
    have he := GroundForm.factor hm hh (mul_nonneg (mul_nonneg hB hh) hc) hD 0 j u w
    change _ ≤ B*h*c*D^2 * Real.sqrt (Rungs.weight M h u) * Real.sqrt (Rungs.weight M h w)
    rw [mul_right_comm _ (Real.sqrt (Rungs.weight M h u))]
    refine le_trans (le_of_eq ?_) he
    change B * ‖J S.A u‖ * (c * h * FlatForm.wt h j * ‖slot S j w‖) =
      B*h*c * 1 * FlatForm.wt h j * (‖J S.A u‖ * ‖slot S j w‖)
    ring
  rw [hit,extra,ite_eq_right hi,inner_zero_left,Complex.zero_re,abs_zero]
  positivity

lemma entry_bound (H : Window F) (hb : ∀ x, |deriv F x| ≤ B)
    (hm : ModelSmooth M) (hh : 0 ≤ h) (hc : 0 ≤ c) (hD : Rungs.constant M ≤ D)
    (hR : Good R) (hr : ∀ p, |R p| ≤ GroundForm.scale h c i j)
    (hu : Mask F u u') (hw : Mask F w w') :
    |cross (entry S R i j) u' w - cross (entry S R i j) u w'| ≤
      2*B*h*c*D^2 * Real.sqrt (Rungs.weight M h u) * Real.sqrt (Rungs.weight M h w) := by
  have hr' : ∀ p, |R p| ≤ GroundForm.scale h c j i := by
    intro p
    rw [GroundForm.scale,mul_right_comm,← GroundForm.scale]
    exact hr p
  rw [commute H hR hu hw]
  refine (abs_sub ..).trans ((add_le_add (hit_bound H hb hm hh hc hD hR hr u w)
    (hit_bound H hb hm hh hc hD hR hr' w u)).trans_eq ?_)
  ring

end Corner.AngularCut
