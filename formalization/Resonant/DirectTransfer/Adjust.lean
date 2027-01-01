module
public import Resonant.DirectTransfer.Regular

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

lemma Trial.jet (H : Trial R β U S₀ l₀ v₀ p₀) (hF : Slices R β U S₀ S L F₀ M₀)
    (E : Setting β U c) (j : Fin k) (hl : Cost R false (fun i => l₀ i j)) (n : ℕ) :
    Jets R true n (fun i => Cluster.rest β (F₀ i) (v₀ i j)) := by
  apply elliptic E hl (H.residual hF j) (fun n => hF.rest E (H.error j n))
  filter_upwards [hF,H.equations] with i hi hh
  simpa only [map_add,map_smul] using hi.inv.remainder hi.at_h.pos hi.ortho (hh j).2

lemma Trial.block (H : Trial R β U S₀ l₀ v₀ p₀) (hF : Slices R β U S₀ S L F₀ M₀)
    (E : Setting β U c) (j : Fin k) :
    Cost R true (fun i => M₀ i (readings β F₀ v₀ i j) - l₀ i j • readings β F₀ v₀ i j) := by
  refine (apply_right ((hF.frame E).clm (get β m)) (H.error j 0).value).congr ?_
  filter_upwards [hF,H.equations] with i hi hh
  have he := hi.inv.project hi.at_h.pos hi.ortho (hh j).2
  rw [map_add,map_smul] at he
  exact (sub_eq_iff_eq_add.mpr he.symm)

structure Fixed (R : Regime ι) (l : ι → Fin k → ℝ) (v : ι → Fin k → X B)
    (T : ι → Frame B m) (M : ι → MatrixR m) (d : ι → Fin k → E m) : Prop where
  ortho : ∀ᶠ i in R.l, Orthonormal ℝ (d i)
  jets : ∀ j n, Jets R true n (fun i => v i j - T i (d i j))
  block : ∀ j, Cost R true (fun i => M i (d i j) - l i j • d i j)

theorem adjust (H : Trial R β U S₀ l₀ v₀ p₀) (hF : Slices R β U S₀ S L F₀ M₀)
    (E : Setting β U c) (hl : ∀ j, Cost R false (fun i => l₀ i j)) :
    ∃ d, Fixed R l₀ v₀ F₀ M₀ d := by
  obtain ⟨d,hd,hc⟩ := AlmostFrame.rectify (H.near hF)
  refine ⟨d,hd,fun j n => ?_,fun j => ?_⟩
  · refine ((H.jet hF E j (hl j) n).sub (hF.apply E (hc j).diff n)).congr ?_
    exact Eventually.of_forall fun i => by
      dsimp only [rest_apply,readings]
      rw [map_sub]
      abel
  · refine (((H.block hF E j).add (apply_right hF.bound (hc j).diff)).sub
      ((hc j).diff.smul (hl j))).congr ?_
    exact Eventually.of_forall fun i => by
      dsimp only
      rw [map_sub,smul_sub]
      abel

end Corner.DirectTransfer
