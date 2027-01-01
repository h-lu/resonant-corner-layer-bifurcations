module
public import Resonant.ReverseTransfer.Count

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

def embed (β : Weight B) : X B →L[ℝ] Physical.H B.d := (emb B).comp β.applyInv

lemma inner (β : Weight B) (u v : X B) : ⟪embed β u, embed β v⟫ = β.mass u v := rfl

lemma rest_estimate (H : Gap β h u T M μ a) (hp : Acts h u w (β.density * (p + μ • w))) :
    a * ‖embed β (Cluster.rest β T w)‖ ≤ ‖embed β p‖ := by
  refine le_trans (H.bound _ _ (H.ortho.rest_zero w) ?_) (H.ortho.contract p)
  simpa only [map_add,map_smul] using H.inv.remainder H.pos H.ortho hp

structure Slice (β : Weight B) (U : Family N) (h : ℝ) (I : Set ℝ)
    (S d : ℝ) (T : Frame B m) (M : MatrixR m) : Prop where
  at_h : At B U h
  ortho : Ortho β T
  inv : Invariant β h (ref B U h) T M
  bounded : ‖M‖ ≤ S
  diag : ∀ j, ∃ l, |l| ≤ S ∧ M (Cluster.axis j) = l • Cluster.axis j
  gap : ∀ μ ∈ I, Gap β h (ref B U h) T M μ d
  spans : ∀ μ ∈ I, ∀ f, WMode B.d U β.field (density N) h μ f →
    ∀ w, Reduce.Realizes B f w → T (get β m T w) = w

lemma slice (ht : At B U h) (hw : Window ν₀ 𝓜 S L k h a t)
    (hc : WCount B.d U β.field (density N) h (Icc a t) m) (hs : 0 < S)
    (hd : 0 < ε) (hp : Margin β U ν₀ 𝓜 h ε a t) :
    ∃ T : Frame B m, ∃ M, Slice β U h (Icc a t) S ε T M := by
  have hD := density_pos N ht.pos
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  obtain ⟨F⟩ := band_of_count A bddAbove_Icc hD hc
  refine ⟨F.put,F.block,ht,F.ortho,?_,F.block_bound hs.le (fun _ => inside hw),?_,?_,?_⟩
  · rw [← A.ref_eq ht]
    exact F.invariant
  · exact fun j => ⟨_,inside hw (F.mem j),F.block_axis j⟩
  · intro μ hm
    rw [← A.ref_eq ht]
    apply F.spans.gap F.invariant hd
    intro i hi
    obtain ⟨f,hf⟩ := A.normalized hD i
    exact (hp _ _ hf hi).1 μ hm
  · exact fun _ hm _ hf _ hr => F.spans.eigen hm hf hr

lemma slices (H : Pullback β U ν₀ 𝓜 S) (E : Setting β U (density N)) (hL : 0 < L)
    (hw : Valid R ν₀ 𝓜 S L k α θ)
    (hc : ∀ᶠ i in R.l, WCount B.d U β.field (density N) (R.h i) (levels α θ i) m) :
    ∃ F : ι → Frame B m, ∃ M : ι → MatrixR m, ∀ᶠ i in R.l,
      Slice β U (R.h i) (levels α θ i) S (R.h i ^ (L+1)) (F i) (M i) := by
  apply select₂
  filter_upwards [E.regular R,hw,hc,H.margin L hw hL le_rfl] with i ht hi hh hp
  exact slice ht hi hh H.pos (Real.rpow_pos_of_pos ht.pos _) hp

end Corner.DirectTransfer
