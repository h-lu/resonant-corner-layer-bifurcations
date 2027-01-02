module
public import Resonant.ShapeOrder.Size

@[expose] public noncomputable section
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}

def XDiff (K : Set ℝ) (F : Family) :=
  ∀ᶠ y in tests K, DifferentiableAt ℝ (fun x => F y.1 (y.2.1,x)) y.2.2

structure Along (K : Set ℝ) (κ : Bool) (n : ℕ) (F : Family) : Prop where
  val : Size K n F
  diff : κ = true → XDiff K F
  slope : κ = true → Size K n (angular F)

lemma XDiff.has (hf : XDiff K F) :
    ∀ᶠ y in tests K, HasDerivAt (fun x => F y.1 (y.2.1,x)) (angular F y.1 y.2) y.2.2 :=
  hf.mono fun _ hd => hd.hasDerivAt

lemma near_x (he : ∀ᶠ y in tests K, F y.1 y.2 = G y.1 y.2) :
    ∀ᶠ y in tests K, (fun x => F y.1 (y.2.1,x)) =ᶠ[𝓝 y.2.2] fun x => G y.1 (y.2.1,x) := by
  apply freq.mpr
  filter_upwards [freq.mp he] with h he ρ hr p hp
  exact Eventually.of_forall fun x => he _ hr (p.1,x) hp

namespace Along

lemma bare (hf : Size K n F) : Along K false n F := ⟨hf,by simp,by simp⟩

lemma build (hf : Size K n F) (hg : Size K n G)
    (he : κ = true → ∀ᶠ y in tests K, HasDerivAt (fun x => F y.1 (y.2.1,x)) (G y.1 y.2) y.2.2) :
    Along K κ n F :=
  ⟨hf,fun h => (he h).mono fun _ hd => hd.differentiableAt,
    fun h => hg.congr ((he h).mono fun _ hd => hd.deriv.symm)⟩

lemma congr (hf : Along K κ n F) (he : ∀ᶠ y in tests K, F y.1 y.2 = G y.1 y.2) :
    Along K κ n G := by
  refine ⟨hf.val.congr he,fun h => ?_,fun h => (hf.slope h).congr ?_⟩
  · filter_upwards [hf.diff h,near_x he] with y hy hr
    exact hy.congr_of_eventuallyEq hr.symm
  exact (near_x he).mono fun _ hr => hr.deriv_eq

lemma lower (hf : Along K κ n F) (h : m ≤ n) : Along K κ m F :=
  ⟨hf.val.lower h,hf.diff,fun he => (hf.slope he).lower h⟩

lemma constant (K : Set ℝ) (κ : Bool) (c : ℝ) : Along K κ 0 (const c) :=
  build (Size.constant K c) (Size.zero K 0) (fun _ => Eventually.of_forall fun y =>
    hasDerivAt_const y.2.2 c)

lemma zero (K : Set ℝ) (κ : Bool) (n : ℕ) : Along K κ n 0 :=
  build (Size.zero K n) (Size.zero K n) (fun _ => Eventually.of_forall fun y =>
    hasDerivAt_const y.2.2 0)

lemma neg (hf : Along K κ n F) : Along K κ n (-F) := by
  cases κ
  · exact bare hf.val.neg
  apply build hf.val.neg (hf.slope rfl).neg
  exact fun _ => (hf.diff rfl).has.mono fun _ hd => hd.neg

lemma add (hf : Along K κ n F) (hg : Along K κ n G) : Along K κ n (F+G) := by
  cases κ
  · exact bare (hf.val.add hg.val)
  apply build (hf.val.add hg.val) ((hf.slope rfl).add (hg.slope rfl))
  intro _
  filter_upwards [(hf.diff rfl).has,(hg.diff rfl).has] with y h₁ h₂
  exact h₁.add h₂

lemma mul (hf : Along K κ n F) (hg : Along K κ m G) : Along K κ (n+m) (F*G) := by
  cases κ
  · exact bare (hf.val.mul hg.val)
  apply build (hf.val.mul hg.val) (((hf.slope rfl).mul hg.val).add (hf.val.mul (hg.slope rfl)))
  intro _
  filter_upwards [(hf.diff rfl).has,(hg.diff rfl).has] with y h₁ h₂
  exact h₁.mul h₂

end Along

end Corner.ShapeOrder
