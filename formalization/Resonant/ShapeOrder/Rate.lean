module
public import Resonant.ShapeOrder.Angular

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

open ShapeSpeed

def Tangent (K : Set ℝ) (σ : Bool) (F G : Family) :=
  ∀ᶠ y in tests K, HasDerivAt (fun t => F (path σ y.1 t) y.2) (G y.1 y.2) 0

def Agree (K : Set ℝ) (F G : Family) :=
  ∀ᶠ y in tests K, (fun q => F q y.2) =ᶠ[𝓝 y.1] fun q => G q y.2

structure Rated (K : Set ℝ) (κ : Bool) (n : ℕ) (F : Family) : Prop where
  val : Along K κ n F
  diff : ∀ σ, Tangent K σ F (dot σ F)
  slope : ∀ σ, Along K κ n (dot σ F)

lemma Agree.at_path (he : Agree K F G) (σ : Bool) :
    ∀ᶠ y in tests K, (fun t => F (path σ y.1 t) y.2) =ᶠ[𝓝 0]
      fun t => G (path σ y.1 t) y.2 := by
  filter_upwards [he] with y hy
  exact hy.comp_tendsto (show Tendsto (path σ y.1) (𝓝 0) (𝓝 y.1) by
    simpa using (smooth_path σ y.1).continuous.tendsto 0)

namespace Rated

lemma build (hf : Along K κ n F)
    (he : ∀ σ, ∃ G, Along K κ n G ∧ Tangent K σ F G) : Rated K κ n F := by
  have hh (σ : Bool) : Tangent K σ F (dot σ F) ∧ Along K κ n (dot σ F) := by
    obtain ⟨G,hg,hd⟩ := he σ
    exact ⟨hd.mono fun _ h => h.differentiableAt.hasDerivAt,
      hg.congr (hd.mono fun _ h => h.deriv.symm)⟩
  exact ⟨hf,fun σ => (hh σ).1,fun σ => (hh σ).2⟩

lemma bare (hf : Rated K κ n F) : Rated K false n F :=
  ⟨Along.bare hf.val.val,hf.diff,fun σ => Along.bare (hf.slope σ).val⟩

lemma lower (hf : Rated K κ n F) (hm : m ≤ n) : Rated K κ m F :=
  ⟨hf.val.lower hm,hf.diff,fun σ => (hf.slope σ).lower hm⟩

lemma congr (hf : Rated K κ n F) (he : Agree K F G) : Rated K κ n G := by
  refine build (hf.val.congr (he.mono fun _ h => h.eq_of_nhds)) fun σ =>
    ⟨_,hf.slope σ,?_⟩
  filter_upwards [hf.diff σ,he.at_path σ] with y hd hg
  exact hd.congr_of_eventuallyEq hg.symm

lemma constant (K : Set ℝ) (κ : Bool) (c : ℝ) : Rated K κ 0 (const c) :=
  build (Along.constant K κ c) fun _ => ⟨_,Along.zero K κ 0,Eventually.of_forall fun _ =>
    hasDerivAt_const 0 c⟩

lemma zero (K : Set ℝ) (κ : Bool) (n : ℕ) : Rated K κ n 0 :=
  build (Along.zero K κ n) fun _ => ⟨_,Along.zero K κ n,Eventually.of_forall fun _ =>
    hasDerivAt_const 0 0⟩

lemma neg (hf : Rated K κ n F) : Rated K κ n (-F) :=
  build hf.val.neg fun σ => ⟨_,(hf.slope σ).neg,(hf.diff σ).mono fun _ hd => hd.neg⟩

lemma add (hf : Rated K κ n F) (hg : Rated K κ n G) : Rated K κ n (F+G) := by
  refine build (hf.val.add hg.val) fun σ => ⟨_,(hf.slope σ).add (hg.slope σ),?_⟩
  filter_upwards [hf.diff σ,hg.diff σ] with y ha hb
  exact ha.add hb

lemma sub (hf : Rated K κ n F) (hg : Rated K κ n G) : Rated K κ n (F-G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : Rated K κ n F) (hg : Rated K κ m G) : Rated K κ (n+m) (F*G) := by
  refine build (hf.val.mul hg.val) fun σ =>
    ⟨_,((hf.slope σ).mul hg.val).add (hf.val.mul (hg.slope σ)),?_⟩
  filter_upwards [hf.diff σ,hg.diff σ] with y ha hb
  simpa only [basepoint] using! ha.mul hb

lemma reverse (hf : Rated K false n F) : Rated K false n (ShapeOrder.reverse F) :=
  ⟨Along.bare hf.val.val.reverse,fun σ => (mirror K).eventually (hf.diff σ),
    fun σ => Along.bare (hf.slope σ).val.reverse⟩

end Rated

end Corner.ShapeOrder
