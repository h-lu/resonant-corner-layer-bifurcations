module
public import Resonant.ModeShell.Leak

@[expose] public noncomputable section
namespace Corner.ModeShell
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible

lemma interchange (hs : Strip.Symmetric T) (x y : graph S.A) :
    conj ⟪x,T y⟫_ℂ = ⟪y,T x⟫_ℂ := 
  (inner_conj_symm (T y) x).trans (hs _ _)

lemma residual (hd : Strip.Valid M h) (he : Equation M h m f x) (I : Set Meridian.Index)
    (y : graph S.A) :
    ⟪J S.A (keep Iᶜ y),rep f⟫_ℂ - conj ⟪keep I x,Strip.patch S M h (keep Iᶜ y)⟫_ℂ =
      ⟪keep Iᶜ y,operator S M h m (keep Iᶜ x)⟫_ℂ := by
  rw [← he,interchange (hd.symm_patch S)]
  conv_lhs => lhs; rhs; rw [← keep_compl I x,map_add]
  rw [inner_add_right,operator_eq S M h m _ (keep I x),
    cross (ModeCut.mem Iᶜ y) (ModeCut.mem I x) disjoint_compl_left,zero_add,add_sub_cancel_left]

lemma transfer (hd : Strip.Valid M h) (he : Equation M h m f y)
    (he' : Equation M h m g x) (I : Set Meridian.Index) :
    ⟪J S.A (keep Iᶜ y),rep g⟫_ℂ =
      conj (⟪J S.A (keep Iᶜ x),rep f⟫_ℂ - conj ⟪keep I y,Strip.patch S M h (keep Iᶜ x)⟫_ℂ) +
        conj ⟪keep I x,Strip.patch S M h (keep Iᶜ y)⟫_ℂ := by
  rw [residual hd he I x,interchange (hd.symm S m),← residual hd he' I y,sub_add_cancel]

lemma conj_flat (h : Negligible R (fun i => ‖A₀ i‖)) :
    Negligible R (fun i => ‖conj (A₀ i)‖) :=
  h.congr (Eventually.of_forall fun _ => Complex.norm_conj _)

lemma Guard.test (G : Guard R S M P N Z₀ r b) (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y) (hu : Centered R Z₀ U)
    (he' : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (V i) (Y₁ i)) (hx : Size R S M d₁ Y₁) :
    Negligible R (fun i => ‖source S V i (cut (exterior Z₀ N r) Y i)‖) := by
  let J := exterior Z₀ N r
  have hs : ∀ᶠ i in R.l, Far (J i) (Z₀ i) (r*N i) :=
    Eventually.of_forall fun i q hq => (lt_of_not_ge (show ¬ reach (Z₀ i) q ≤ r*N i from hq)).le
  have ht : Negligible R (fun i => ‖source S U i (cut J Y₁ i)‖) := by
    intro e
    exact (hu.outside H G.radius hs S M (e-d₁)).test
      (Eventually.of_forall fun _ => ModeCut.mem _ _) (hx.project J)
  have h₁ := conj_flat (G.inner_patch E H he hy hu hx)
  have h₂ := conj_flat (G.outer_patch E H he hy hu hx)
  refine ((conj_flat (ht.minus h₁)).plus h₂).congr ?_
  filter_upwards [R.down.eventually (Strip.valid E.smooth),he,he'] with i hd hi hj
  exact congrArg norm (transfer hd hi hj (core Z₀ N r i))

end Corner.ModeShell
