module
public import Resonant.ReverseTransfer.Project

@[expose] public noncomputable section
namespace Corner.ReverseTransfer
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
open BandTransfer
variable {l₀ : ι → Fin m → ℝ} {f₀ : ι → Fin m → Field N}
    {w₀ y₀ : ι → Fin m → Packet r₀} {ℓ : ι → ℝ}

lemma exists_small (E : Setting β U (density N)) (R : Regime ι) (α θ : ι → ℝ) :
    ∀ᶠ i in R.l, ∃ m, WCount B.d U β.field (density N) (R.h i) (levels α θ i) m := by
  filter_upwards [E.regular R,E.positive R] with i ht hc
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  exact ⟨_,A.count bddAbove_Icc hc⟩

lemma extract {m n : ℕ} (hw : WCount B.d U β.field (density N) h I m) (hn : n ≤ m) :
    ∃ l : Fin n → ℝ, ∃ f, Modes β U h I l f := by
  obtain ⟨l,f,hl,hf⟩ := hw.1
  exact ⟨_,_,fun j => hl (Fin.castLE hn j),fun j q hjq =>
    hf _ _ (fun he => hjq (Fin.ext (congrArg (@Fin.val m) he)))⟩

lemma Pullback.upper (H : Pullback β U ν₀ 𝓜 S) (hw : Valid R ν₀ 𝓜 S L k α θ) :
    ∀ᶠ i in R.l, ∀ m, WCount B.d U β.field (density N) (R.h i) (levels α θ i) m → m ≤ k := by
  let p (i : ι) := ¬∀ m, WCount B.d U β.field (density N) (R.h i) (levels α θ i) m → m ≤ k
  let T := under R p
  apply avoid_bad
  have he : ∀ᶠ i in T.l, ∃ l : Fin (k+1) → ℝ, ∃ f, Modes β U (T.h i) (levels α θ i) l f := by
    filter_upwards [under_mem R p] with i hi
    unfold p at hi
    push Not at hi
    obtain ⟨m,hw,hm⟩ := hi
    exact extract hw hm
  obtain ⟨l,f,hf⟩ := select₂ he
  have ht : Valid T ν₀ 𝓜 S L k α θ := Filter.Eventually.filter_mono (below R p) hw
  have hm : ∀ᶠ i in T.l, Modes β U (T.h i) (Icc (-(2*S)) (2*S)) (l i) (f i) := by
    filter_upwards [hf,ht] with i hi hh
    refine ⟨fun j => ⟨abs_le.mp ?_,(hi.1 j).2⟩,hi.2⟩
    linarith [inside hh (hi.1 j).1,H.pos]
  obtain ⟨w,y,ht'⟩ := H.transport hm
  exact (ht'.dimension (FieldEnergy.systems H.calibrated H.models T) ht
    (hf.mono fun _ hi j => (hi.1 j).1)).mono fun _ hk => Nat.not_succ_le_self _ hk

lemma Pullback.compared (H : Pullback β U ν₀ 𝓜 S) (hw : Valid R ν₀ 𝓜 S L k α θ)
    (hc : ∀ᶠ i in R.l, WCount B.d U β.field (density N) (R.h i) (levels α θ i) k) :
    Compared R ν₀ 𝓜 β U S k α θ := by
  refine ⟨hc,fun n => ?_⟩
  let d := max L (n+1 : ℝ)
  have hn : (n:ℝ)+1 ≤ d := le_max_right _ _
  refine ⟨d+1,under_iff.mpr ?_⟩
  filter_upwards [hc,hw,H.margin L hw (d := d) (by positivity) (le_max_left ..),
    margin_small R d,R.scale] with i hi ht hh hr hs hv
  refine ⟨fun _ hz => abs_le.mp (inside ht hz),hi,fun μ f hm he => ?_⟩
  have ho := hh μ f hm he
  exact ⟨ho.2 _ hv (hr.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hn)),ho.1⟩

end Corner.ReverseTransfer
