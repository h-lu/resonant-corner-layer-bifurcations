module
public import Resonant.RadialGround.Comparison

@[expose] public noncomputable section
namespace Corner.RadialGap
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}
open RadialGround
variable {δ ε M C : ℝ} {κ : Line → ℝ}

structure Barrier (N : ℕ) (h L : ℝ) (V : Line) (δ : ℝ) (κ : Line → ℝ) : Prop where
  linear : ∀ f g, Profile f → Profile g → ∀ a : ℝ, κ (g-a • f) = κ g - a * κ f
  bound : ∀ f, Profile f → κ f = 0 → δ * dot N f f ≤ ShellRadial.energy N h L V f

lemma profile_sub (hf : Profile f) (hg : Profile g) : Profile (f-g) := by
  have hd (r) (hr : r ∈ band) : deriv (f-g) r = deriv f r - deriv g r :=
    deriv_sub (hf.diff hr) (hg.diff hr)
  refine ⟨fun r hr => (hf.reg r hr).sub (hg.reg r hr),?_,?_⟩
  · rw [hd _ (by norm_num [band]),hf.left,hg.left,sub_zero]
  rw [hd _ (by norm_num [band]),hf.right,hg.right,sub_zero]

lemma mass_sub (hf : Profile f) (hg : Profile g) (ho : dot N f g = 0) :
    dot N (g-f) (g-f) = dot N g g + dot N f f := by
  have he := hg.cont.sub hf.cont
  rw [dot_sub N hg.cont hf.cont he,dot_comm,dot_comm N f,dot_sub N hg.cont hf.cont hg.cont,
    dot_sub N hg.cont hf.cont hf.cont,ho,dot_comm N g f,ho]
  ring

lemma energy_sub (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Channel N h L V₀ μ f) (hg : Profile g) (ho : dot N f g = 0) :
    ShellRadial.energy N h L V₀ (g-f) =
      ShellRadial.energy N h L V₀ g + μ * dot N f f := by
  have ha := profile_sub hg hf.toProfile
  have h₁ := op_cont hc ha N h L
  have h₂ := op_cont hc hg N h L
  rw [ShellRadial.energy,mul_sub,rad_sub N (h₁.mul hg.cont) (h₁.mul hf.cont),
    radial_symmetric hN hh hc ha hg,radial_symmetric hN hh hc ha hf.toProfile,
    mul_sub,rad_sub N (h₂.mul hg.cont) (h₂.mul hf.cont),hf.pair,
    radial_symmetric hN hh hc hg hf.toProfile,hf.pair]
  change ShellRadial.energy N h L V₀ g - μ * dot N f g - μ * dot N f (g-f) = _
  rw [dot_comm N f (g-f),dot_sub N hg.cont hf.cont hf.cont,dot_comm N g f,ho]
  ring



lemma Barrier.separates (H : Barrier N h L V₀ δ κ)
    (hf : UnitState N h L V₀ μ f) (hμ : μ < δ) : κ f ≠ 0 := by
  intro he
  have ht := H.bound _ hf.toProfile he
  rw [dot,hf.unit,mul_one,hf.energy_eq] at ht
  exact hμ.not_ge ht

lemma Barrier.orthogonal (H : Barrier N h L V₀ δ κ) (hN : 2 ≤ N)
    (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : UnitState N h L V₀ μ f) (hμ : μ < δ)
    (hg : Profile g) (ho : dot N f g = 0) :
    δ * dot N g g ≤ ShellRadial.energy N h L V₀ g := by
  let a := κ g / κ f
  have hu := hf.toChannel.smul a
  have he := H.bound _ (profile_sub hg hu.toProfile)
    ((H.linear _ _ hf.toProfile hg a).trans
      (sub_eq_zero.mpr (div_mul_cancel₀ _ (H.separates hf hμ)).symm))
  have ht : dot N (a • f) g = 0 := by rw [dot_smul,ho,mul_zero]
  rw [mass_sub hu.toProfile hg ht,energy_sub hN hh hc hu hg ht] at he
  linarith only [he,mul_le_mul_of_nonneg_right hμ.le (dot_nonneg N (a • f))]

lemma orthogonal (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Channel N h L V₀ μ f) (hg : Channel N h L V₀ ν g) (hne : μ ≠ ν) :
    dot N f g = 0 := by
  have he := radial_symmetric hN hh hc hf.toProfile hg.toProfile L
  rw [hf.pair,hg.pair,mul_comm g] at he
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he))).resolve_left
    (sub_ne_zero.mpr hne)

lemma Barrier.unique (H : Barrier N h L V₀ δ κ) (hN : 2 ≤ N)
    (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : UnitState N h L V₀ μ f) (hμ : μ < δ)
    (hg : UnitState N h L V₀ ν g) (hν : ν < δ) : μ = ν := by
  by_contra hn
  have he := H.orthogonal hN hh hc hf hμ hg.toProfile
    (RadialGap.orthogonal hN hh hc hf.toChannel hg.toChannel hn)
  rw [dot,hg.unit,mul_one,hg.energy_eq] at he
  exact hν.not_ge he


end Corner.RadialGap
