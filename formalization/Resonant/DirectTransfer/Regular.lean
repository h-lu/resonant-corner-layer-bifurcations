module
public import Resonant.DirectTransfer.Lift

@[expose] public noncomputable section
namespace Corner.DirectTransfer
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer ReverseTransfer LogBounds
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}

variable {flat : Bool}

lemma constant_rate (h : ∀ᶠ i in R.l, ‖f₁ i‖ ≤ S) : Cost R false f₁ :=
  Cost.of_le (Rate.const R (abs_nonneg S)) (h.mono fun _ hi => hi.trans (le_abs_self _))

lemma Slices.bound (H : Slices R β U S₀ S L F₀ M₀) : Cost R false M₀ :=
  constant_rate (H.mono fun _ hi => hi.bounded)

lemma Slices.axis (H : Slices R β U S₀ S L F₀ M₀) (E : Setting β U c) (j : Fin m) (n : ℕ) :
    Jets R false n (fun i => F₀ i (Cluster.axis j)) := by
  have hd : ∀ᶠ i in R.l, ∃ l, ∃ _ : Unit,
      |l| ≤ S ∧ M₀ i (Cluster.axis j) = l • Cluster.axis j :=
    H.mono fun _ hi => (hi.diag j).imp fun _ h => ⟨(),h⟩
  obtain ⟨l,_,hl⟩ := select₂ hd
  have hc : Cost R false l := constant_rate (hl.mono fun _ h => (Real.norm_eq_abs _).le.trans h.1)
  apply elliptic E hc _ (Mixed.zero_jets B R false)
  · filter_upwards [H,hl] with i hi hh
    rw [zero_add,← map_smul,← hh.2]
    exact hi.inv _
  · apply constant_rate (S := 1)
    filter_upwards [H] with i hi
    apply le_of_sq_le_sq _ zero_le_one
    rw [← real_inner_self_eq_norm_sq,inner,hi.ortho.inner,inner_axis]
    simp [Cluster.axis]

lemma Slices.frame (H : Slices R β U S₀ S L F₀ M₀) (E : Setting β U c) : Cost R false F₀ :=
  column_cost fun j => (H.axis E j 0).value

lemma sum_jets {κ : Type} (s : Finset κ) {f : ι → κ → X B}
    (hf : ∀ j, Jets R flat n (fun i => f i j)) :
    Jets R flat n (fun i => ∑ j ∈ s, f i j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Mixed.zero_jets B R flat n
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (hf j).add ih

lemma Slices.apply (H : Slices R β U S₀ S L F₀ M₀) (E : Setting β U c) {x : ι → Corner.E m}
    (hx : Cost R flat x) (n : ℕ) : Jets R flat n (fun i => F₀ i (x i)) := by
  apply (sum_jets Finset.univ fun j =>
    jet_scalar (hx.clm (EuclideanSpace.proj j)) (H.axis E j n)).congr
  exact Eventually.of_forall fun i => cols _ _

lemma Slices.rest (H : Slices R β U S₀ S L F₀ M₀) (E : Setting β U c)
    (hp : Jets R flat n V) : Jets R flat n (fun i => Cluster.rest β (F₀ i) (V i)) :=
  hp.sub (H.apply E (apply_right ((H.frame E).clm (get β m)) hp.value) _)

end Corner.DirectTransfer
