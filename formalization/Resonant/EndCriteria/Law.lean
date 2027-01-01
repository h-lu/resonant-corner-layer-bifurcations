module
public import Resonant.EndCriteria.Threshold

@[expose] public noncomputable section
namespace Corner.EndCriteria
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}

abbrev Index := ℝ × (ℕ × ℕ)
def meridian (i : Index) := i.2.1
def degree (i : Index) := i.2.2

def wanted (Y : Cylinder) (L : Corner.Levels) (h : ℝ) :=
  {j : ℕ × ℕ | 0 < j.1 ∧ High h j.1 ∧ meanLevel L h j.1 j.2 = 0 ∧
    if Y.toroidal then 0 < j.2 else j.2 = 0}

def centers (Y : Cylinder) (L : Corner.Levels) :=
  RankOne.across BandTransfer.small (wanted Y L)

lemma all_iff {F : Index → Prop} :
    (∀ᶠ i in (centers Y₀ L₁).l, F i) ↔
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j ∈ wanted Y₀ L₁ h, F (h,j) := Iff.rfl

lemma center_plane (ht : Y₀.toroidal = false) :
    CentersAt (centers Y₀ L₁) Y₀ L₁ meridian degree 2 := by
  apply all_iff.mpr
  filter_upwards with h j hj
  obtain ⟨_,hh,he,hm⟩ := hj
  simp only [ht,Bool.false_eq_true,ite_false] at hm
  exact ⟨⟨Or.inr hm,hh,he⟩,ite_eq_left hm⟩

lemma center_torus (ht : Y₀.toroidal = true) :
    CentersAt (centers Y₀ L₁) Y₀ L₁ meridian degree 4 := by
  apply all_iff.mpr
  filter_upwards with h j hj
  obtain ⟨_,hh,he,hm⟩ := hj
  simp only [ht,ite_true] at hm
  exact ⟨⟨Or.inl ht,hh,he⟩,ite_eq_right hm.ne'⟩

lemma plane (G : Source ν₀ Y₀ L₁ ψ β U P₃) (ht : Y₀.toroidal = false)
    (D : Ready (centers Y₀ L₁) ν₀ Y₀ β U P₃ 2 false 0 0) :
    EndLaw ν₀ B.d U β.field Y₀ L₁ ψ := by
  obtain ⟨r,hr,he⟩ := realize G (center_plane ht) D
  refine ⟨r,hr,fun M θ ho hm => ?_⟩
  filter_upwards [he M θ ho hm] with A ha
  filter_upwards [ha] with p hp
  obtain ⟨T,hT,C₀,hC,h⟩ := hp
  refine ⟨T,hT,C₀,hC,?_⟩
  filter_upwards [all_iff.mp h] with H hh n m hn hi h₀
  rw [ht,ite_eq_right (by decide)]
  intro hm
  exact hh (n,m) ⟨hn,hi,h₀,by simpa [ht] using hm⟩

def Valid (R : Regime ι) (v : Normal) (Y : Cylinder) (ψ : Traveling) (n m : ι → ℕ)
    (b c : ι → ℝ) :=
  ∀ᶠ i in R.l, Coefficients v Y (R.h i) (m i) (ψ (R.h i) (n i) (m i)) (b i) (c i) ∧
    0 < b i ∧ b i+c i ≠ 0 ∧ b i-c i ≠ 0

lemma torus (G : Source ν₀ Y₀ L₁ ψ β U P₃) (ht : Y₀.toroidal = true)
    {b c : Index → ℝ}
    (hv : Valid (centers Y₀ L₁) ν₀ Y₀ ψ meridian degree b c)
    (D : Ready (centers Y₀ L₁) ν₀ Y₀ β U P₃ 4 true b c) :
    EndLaw ν₀ B.d U β.field Y₀ L₁ ψ := by
  obtain ⟨r,hr,he⟩ := realize G (center_torus ht) D
  refine ⟨r,hr,fun M θ ho hm => ?_⟩
  filter_upwards [he M θ ho hm] with A ha
  filter_upwards [ha] with p hp
  obtain ⟨T,hT,C₀,hC,h⟩ := hp
  refine ⟨T,hT,C₀,hC,?_⟩
  filter_upwards [all_iff.mp (h.and hv)] with H hh n m hn hi h₀
  rw [ite_eq_left ht]
  intro hm
  obtain ⟨hx,hb,hb',hc,hd⟩ := hh (n,m) ⟨hn,hi,h₀,by simpa [ht] using hm⟩
  exact ⟨_,_,hb,hb',hc,hd,hx⟩

end Corner.EndCriteria
