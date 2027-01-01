module
public import Resonant.ModeShell.Guard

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

def exterior (Z : ι → ℤ) (N : ι → ℕ) (r : ℝ) := fun i => (disk (Z i) (N i) r)ᶜ

lemma separated_patch (E : Estimates v S M) (H : Large R N)
    (hy : Size R S M d Y) (hx : Size R S M d₁ Y₁)
    (hr : r ≤ 1) (hrs : r < s) (Z : ι → ℤ) :
    Negligible R (fun i =>
      ‖patching M R (cut (exterior Z N s) Y) i (cut (core Z N r) Y₁ i)‖) := by
  intro e
  have hc : Covered R N (core Z N r) := cover hr R Z N
  have hp := apart E H (hy.project (exterior Z N s)) (K₀ := exterior Z N s)
    (Eventually.of_forall fun _ => ModeCut.mem _ _) hc (sub_pos.mpr hrs)
    (Eventually.of_forall fun _ => inside _ _ _ _) (e-d₁)
  exact hp.test (Eventually.of_forall fun _ => ModeCut.mem _ _) (hx.project _)

lemma Guard.outer_patch (G : Guard R S M P N Z₀ r b) (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y) (hu : Centered R Z₀ U) (hx : Size R S M d₁ Y₁) :
    Negligible R (fun i =>
      ‖patching M R (cut (exterior Z₀ N r) Y) i (cut (core Z₀ N r) Y₁ i)‖) := by
  let I := exterior Z₀ N r
  let K := exterior Z₀ N (r+b)
  let L := fun i => I i \ K i
  have hi (i) : K i ⊆ I i := compl_subset_compl.mpr
    (increasing _ _ (le_add_of_nonneg_right G.pos.le))
  have hl (i) : L i ⊆ edge Z₀ N r b i := fun _ h =>
    ⟨not_not.mp h.2,fun ht => h.1 (increasing _ _ (sub_le_self _ G.pos.le) ht)⟩
  have near : Negligible R (fun i =>
      ‖patching M R (cut L Y) i (cut (core Z₀ N r) Y₁ i)‖) := by
    intro e
    have ht : Size R S M (e-d₁) (cut (edge Z₀ N r b) Y) := G.decay E H he hy hu _
    exact (patch_cost E (ht.subset (Eventually.of_forall hl)) (core Z₀ N r)).test
      (Eventually.of_forall fun _ => ModeCut.mem _ _) (hx.project _)
  have far := separated_patch E H hy hx (show r ≤ 1 by linarith [G.outer,G.pos])
    (lt_add_of_pos_right r G.pos) Z₀
  refine (near.plus far).congr ?_
  filter_upwards with i
  unfold patching cut L
  rw [← subtract (hi i),map_sub,inner_sub_right,sub_add_cancel]

lemma Guard.inner_patch (G : Guard R S M P N Z₀ r b) (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y) (hu : Centered R Z₀ U) (hx : Size R S M d₁ Y₁) :
    Negligible R (fun i =>
      ‖patching M R (cut (exterior Z₀ N r) Y₁) i (cut (core Z₀ N r) Y i)‖) := by
  let I := core Z₀ N r
  let K := core Z₀ N (r-b)
  let L := fun i => I i \ K i
  have hi (i) : K i ⊆ I i := increasing _ _ (sub_le_self _ G.pos.le)
  have hl (i) : L i ⊆ edge Z₀ N r b i := fun _ h =>
    ⟨increasing _ _ (le_add_of_nonneg_right G.pos.le) h.1,h.2⟩
  have near : Negligible R (fun i =>
      ‖patching M R (cut (exterior Z₀ N r) Y₁) i (cut L Y i)‖) := by
    intro e
    have ht : Size R S M (e-d₁) (cut (edge Z₀ N r b) Y) := G.decay E H he hy hu _
    exact (patch_cost E (hx.project _) L).test (Eventually.of_forall fun _ => ModeCut.mem _ _)
      (ht.subset (Eventually.of_forall hl))
  have far := separated_patch E H hx hy (show r-b ≤ 1 by linarith [G.outer,G.pos])
    (sub_lt_self r G.pos) Z₀
  refine (near.plus far).congr ?_
  filter_upwards with i
  unfold patching cut L
  rw [← subtract (hi i),inner_sub_left,sub_add_cancel]

end Corner.ModeShell
