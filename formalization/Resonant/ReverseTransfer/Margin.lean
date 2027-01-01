module
public import Resonant.ReverseTransfer.Protect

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

lemma separated_back (hw : Window ν₀ 𝓜 S L k h a t)
    {u : Packet r₀} (hu : MMode ν₀ 𝓜 h μ u)
    (hm : μ ∈ Icc a t) (hz : s ∉ Icc a t) : h^L ≤ |μ-s| := by
  obtain ⟨ha,ht⟩ := hw.2.2.2.2 _ _ hu
  rcases not_and_or.mp hz with ha' | ht'
  · have h' : s < a := lt_of_not_ge ha'
    rw [abs_of_nonneg (sub_nonneg.mpr hm.1)] at ha
    linarith [le_abs_self (μ-s)]
  · have h' : t < s := lt_of_not_ge ht'
    rw [abs_of_nonpos (sub_nonpos.mpr hm.2)] at ht
    linarith [neg_le_abs (μ-s)]

def Margin (β : Weight B) (U : Family N) (v : Normal) (M : Fin r₀ → Cylinder)
    (h d a t : ℝ) :=
  ∀ μ f, WMode B.d U β.field (density N) h μ f → μ ∉ Icc a t →
    (∀ z ∈ Icc a t, d ≤ |μ-z|) ∧
    (∀ q : ℝ, Covers v M h a t q → 2*d ≤ h^q → d ≤ |μ|)

lemma margin (hw : Window ν₀ 𝓜 S L k h a t) (hp : Protected β U ν₀ 𝓜 S h ε)
    (hs : ε ≤ S) (hl : 2*ε ≤ h^L) : Margin β U ν₀ 𝓜 h ε a t := by
  intro μ f hm hn
  by_cases hh : |μ| ≤ 2*S
  · obtain ⟨l,u,hu,hc⟩ := hp _ _ hm hh
    have hd : l ∉ Icc a t := fun h => by linarith [abs_nonneg (l-μ),separated_back hw hu h hn]
    constructor
    · intro z hz
      linarith [separate hw hu hd hz,abs_sub_le l μ z]
    · intro q hq he
      have ht : ¬ |l| ≤ h^q := fun h => hd (hq _ _ hu h)
      linarith [abs_sub_abs_le_abs_sub l μ]
  exact ⟨fun z hz => by linarith [inside hw hz,abs_sub_abs_le_abs_sub μ z],
    fun _ _ _ => by linarith [abs_nonneg μ]⟩

lemma margin_small (R : Regime ι) (L : ℝ) :
    ∀ᶠ i in R.l, 2 * R.h i ^ (L+1) ≤ R.h i ^ L := by
  filter_upwards [R.pos,R.zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with i hi hh
  rw [Real.rpow_add_one hi.ne',mul_left_comm]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hi _).le (by linarith)

lemma Pullback.margin (H : Pullback β U ν₀ 𝓜 S) (L : ℝ) (hw : Valid R ν₀ 𝓜 S L k α θ)
    {d : ℝ} (hd : 0 < d) (hl : L ≤ d) :
    ∀ᶠ i in R.l, Margin β U ν₀ 𝓜 (R.h i) (R.h i ^ (d+1)) (α i) (θ i) := by
  filter_upwards [hw,H.protect R (d+1),margin_small R d,R.scale,
    (R.rpow (by linarith : 0 < d+1)).eventually (gt_mem_nhds H.pos)] with i hi hp hh hs hu
  exact ReverseTransfer.margin hi hp hu.le (hh.trans
    (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hl))

end Corner.ReverseTransfer
