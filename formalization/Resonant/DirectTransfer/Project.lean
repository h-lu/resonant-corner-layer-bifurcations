module
public import Resonant.DirectTransfer.Slice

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

structure Trial (R : Regime ι) (β : Weight B) (U : Family N) (I : ι → Set ℝ)
    (l : ι → Fin k → ℝ) (v p : ι → Fin k → X B) : Prop where
  equations : ∀ᶠ i in R.l, ∀ j, l i j ∈ I i ∧ Acts (R.h i) (ref B U (R.h i))
    (v i j) (β.density * (p i j + l i j • v i j))
  mass : ∀ j q, Approx R (fun i => β.mass (v i j) (v i q)) (fun _ => if j = q then 1 else 0)
  error : ∀ j n, Jets R true n (fun i => p i j)

def Slices (R : Regime ι) (β : Weight B) (U : Family N) (I : ι → Set ℝ)
    (S L : ℝ) (F : ι → Frame B m) (M : ι → MatrixR m) :=
  ∀ᶠ i in R.l, Slice β U (R.h i) (I i) S (R.h i ^ L) (F i) (M i)

def readings (β : Weight B) (F : ι → Frame B m) (v : ι → Fin k → X B) :=
  fun i j => get β m (F i) (v i j)

lemma Trial.residual (H : Trial R β U S₀ l₀ v₀ p₀) (hF : Slices R β U S₀ S L F₀ M₀)
    (j : Fin k) :
    Cost R true (fun i => embed β (Cluster.rest β (F₀ i) (v₀ i j))) := by
  refine Cost.of_le (Rate.prod (RankOne.inv_power R L)
    (((H.error j 0).value).clm (embed β)) (Eventually.of_forall fun _ => norm_nonneg _)) ?_
  filter_upwards [H.equations,hF,R.pos] with i hi hf hp
  have hh := rest_estimate (hf.gap _ (hi j).1) (hi j).2
  have ht := Real.rpow_pos_of_pos hp L
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (le_inv_mul_iff₀ ht).mpr hh

lemma Trial.project (H : Trial R β U S₀ l₀ v₀ p₀) (hF : Slices R β U S₀ S L F₀ M₀)
    (j : Fin k) : Approx R (fun i => embed β (F₀ i (readings β F₀ v₀ i j)))
      (fun i => embed β (v₀ i j)) := by
  apply Approx.symm
  have hn : Approx R (fun i => ⟪embed β (v₀ i j),embed β (v₀ i j)⟫) (fun _ => 1) := by
    simpa only [inner,ite_true] using H.mass j j
  have hd : Cost R true (fun i => embed β (v₀ i j) - embed β (F₀ i (readings β F₀ v₀ i j))) :=
    (H.residual hF j).congr (Eventually.of_forall fun i => (map_sub _ _ _).symm)
  exact ⟨((AlmostFrame.cost_unit hn).sub hd.bounded).congr (Eventually.of_forall fun i =>
    (sub_sub_cancel _ _).symm),hd⟩

lemma Trial.near (H : Trial R β U S₀ l₀ v₀ p₀) (hF : Slices R β U S₀ S L F₀ M₀) :
    AlmostFrame.Near R (readings β F₀ v₀) := by
  intro j q
  refine ((AlmostFrame.inner_close (H.project hF j) (H.project hF q)).trans (H.mass j q)).congr
    ?_ EventuallyEq.rfl
  filter_upwards [hF] with i hi
  rw [inner,hi.ortho.inner]

end Corner.DirectTransfer
