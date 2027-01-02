module
public import Resonant.PoleForm.Patch
public import Resonant.PoleForm.Polar

@[expose] public noncomputable section
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000


variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)

def changeOp (S : Scale) (G : Block v P) (x y h t : ℝ) (m : ℕ) :=
  operator S (G.Y y) t m - operator S (G.Y x) h m

def main (M : Cylinder) (h a b : ℝ) (u : graph S.A) :=
  a * angularEnergy M h u + b * Rayleigh.mass u

lemma expand (M : Cylinder) (h : ℝ) (m : ℕ) (u : graph S.A) :
    energy (operator S M h m) u = energy (central S M h) u +
      (h*m)^2 * Rayleigh.mass u + energy (Strip.patch S M h) u := by
  rw [energy,ModeCut.operator_eq,Complex.add_re]
  exact congrArg (· + _) (Rayleigh.energy_add ..)

lemma split (G : Block v P) (hx : 0 < x) (hh : 0 < h) (hy : y-x ≠ 0)
    (t : ℝ) (m : ℕ) (u : graph S.A) :
    energy (changeOp S G x y h t m) u =
      (y-x) * main (G.Y x) h (rate x y (h*x) (t*y))
        (((t*m)^2-(h*m)^2)/(y-x)) u +
      (correction G u (y,t) - correction G u (x,h)) := by
  have he : energy (changeOp S G x y h t m) u =
      energy (operator S (G.Y y) t m) u - energy (operator S (G.Y x) h m) u := by
    rw [energy,changeOp,sub_apply,inner_sub_right,Complex.sub_re]; rfl
  rw [he,expand,expand,Rungs.central_eq,Rungs.central_eq,main,angularEnergy]
  simp only [show ∀ r, (G.Y r).ρ = r from fun _ => rfl,rate,dilation,correction]
  field_simp
  ring

lemma main_bound (M : Cylinder) (h a b : ℝ) (u : graph S.A) :
    |main M h a b u| ≤ (|a| + |b|) * Rungs.weight M h u := by
  have he := bounded_kinetic M h u
  unfold main
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg he.1,abs_of_nonneg (show 0 ≤ Rayleigh.mass u from sq_nonneg _),
    add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he.2 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (mass_weight ..) (abs_nonneg _))

lemma main_sub (M : Cylinder) (h a b A B : ℝ) (u : graph S.A) :
    main M h a b u - main M h A B u = main M h (a-A) (b-B) u := by
  unfold main; ring

include H₀ hs
lemma approximation (ht : Tendsto (fun i => (R.h i*D₀ i)^2) R.l (𝓝 μ))
    (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ u : graph S.A,
      |energy (changeOp S G x (Y i) (R.h i) (T i) (D₀ i)) u -
        (Y i-x) * main (G.Y x) (R.h i) (2*(1-s)/x) (-2*s/x*μ) u| ≤
        ε * |Y i-x| * Rungs.weight (G.Y x) (R.h i) u := by
  have h₁ := ((horizontal_limit H₀).sub_const (2*(1-s)/x)).abs
  have h₂ := ((vertical_limit H₀ ht).sub_const (-2*s/x*μ)).abs
  have h₃ := h₁.add h₂
  rw [sub_self,sub_self,abs_zero,zero_add] at h₃
  filter_upwards [h₃.eventually (ge_mem_nhds (half_pos hε)),apart H₀,R.pos,
    patch_diff H₀ hs (half_pos hε)] with i he hh hp hi u
  rw [split G (xpos H₀) hp hh,add_sub_right_comm,← mul_sub,main_sub]
  refine (abs_add_le ..).trans ((add_le_add (b := |Y i-x| * (ε/2 * Rungs.weight (G.Y x) (R.h i) u)) ?_ (hi u)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((main_bound ..).trans
      (mul_le_mul_of_nonneg_right he (Rungs.weight_nn ..))) (abs_nonneg _)
  exact le_of_eq (by ring)

omit H₀ hs
def Difference (M : Cylinder) (h : ℝ) (Q : Op S) (δ C : ℝ) : Prop :=
  ∀ u w, |(⟪u,Q w⟫_ℂ).re| ≤ C * |δ| * normE M h u * normE M h w

lemma estimate {Q : Op S} (hq : Strip.Symmetric Q)
    (he : ∀ u : graph S.A, |energy Q u - δ * main M h a b u| ≤
        1 * |δ| * Rungs.weight M h u) : Difference M h Q δ (1+(|a|+|b|)) := by
  apply cross hq
  intro u
  have ht := (abs_add_le ..).trans (add_le_add (he u)
    (show |δ * main M h a b u| ≤ |δ| * ((|a|+|b|) * Rungs.weight M h u) by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (main_bound ..) (abs_nonneg _)))
  rw [sub_add_cancel] at ht
  exact ht.trans_eq (by ring)

include H₀ hs
theorem difference (ht : Tendsto (fun i => (R.h i*D₀ i)^2) R.l (𝓝 μ)) :
    ∃ C > 0, ∀ᶠ i in R.l, Difference (G.Y x) (R.h i)
      (changeOp S G x (Y i) (R.h i) (T i) (D₀ i)) (Y i-x) C := by
  refine ⟨1+(|2*(1-s)/x|+|-2*s/x*μ|),by positivity,?_⟩
  filter_upwards [approximation H₀ hs ht one_pos,PoleSource.allowed H₀] with i he hi
  exact estimate (symmetric_sub (hi.2.valid.symm S _) (hi.1.valid.symm S _)) he

end Corner.PoleForm
