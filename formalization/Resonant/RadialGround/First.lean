module
public import Resonant.RadialGround.Spectrum

@[expose] public noncomputable section
namespace Corner.RadialGround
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

namespace Spectrum
variable (S : Spectrum N h L V₀)

def Active (i : ℕ) := ∃ r ∈ band, S.vec i r ≠ 0

lemma inactive {i : ℕ} (hi : ¬ S.Active i) (f : Line) : dot N f (S.vec i) = 0 := by
  have he : EqOn (f*S.vec i) 0 interiorR := by
    intro x hx
    have hz : S.vec i x = 0 := by_contra (fun h => hi ⟨x,inner_band hx,h⟩)
    simp [hz]
  rw [dot,rad_congr N he]
  simp [radialInt]

lemma total (hf : ContinuousOn f band) (hz : ∀ i, dot N f (S.vec i) = 0) : EqOn f 0 band := by
  have hh := S.parseval f f hf hf
  simp only [hz,mul_zero] at hh
  intro r hr
  by_contra hn
  exact (dot_pos N hf ⟨r,hr,hn⟩).ne' (hh.unique hasSum_zero)

lemma active : ∃ i, S.Active i := by
  by_contra! hz
  have he := S.total (f := fun _ => 1) continuousOn_const (fun i => S.inactive (hz i) _)
  exact one_ne_zero (he (show (1:ℝ) ∈ band by norm_num [band]))

def bottom := S.val (Nat.find S.active)

lemma minimal {i} (hi : S.Active i) : S.bottom ≤ S.val i :=
  S.mono (Nat.find_min' S.active hi)

lemma state : ∃ f, UnitState N h L V₀ S.bottom f := by
  obtain ⟨_,_,hu⟩ := (S.eqn _).normalize (Nat.find_spec S.active)
  exact ⟨_,hu⟩

lemma diff_nonneg (f : Line) (i : ℕ) :
    0 ≤ (S.val i - S.bottom) * dot N f (S.vec i)^2 := by
  by_cases hi : S.Active i
  · exact mul_nonneg (sub_nonneg.mpr (S.minimal hi)) (sq_nonneg _)
  simp [S.inactive hi f]

lemma sum_diff (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band) (hf : Profile f) :
    HasSum (fun i => (S.val i - S.bottom) * dot N f (S.vec i)^2)
      (ShellRadial.energy N h L V₀ f - S.bottom * dot N f f) := by
  have he := S.parseval _ _ (op_cont hc hf N h L) hf.cont
  refine (he.sub ((S.parseval _ _ hf.cont hf.cont).mul_left S.bottom)).congr_fun ?_
  intro i
  have ht : dot N (op N h L V₀ f) (S.vec i) = S.val i * dot N f (S.vec i) := by
    rw [dot,radial_symmetric hN hh hc hf (S.eqn i).toProfile,(S.eqn i).pair,dot,mul_comm f]
  rw [ht]
  ring

lemma defect (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band) (hf : Profile f) (i : ℕ) :
    (S.val i - S.bottom) * dot N f (S.vec i)^2 ≤
      ShellRadial.energy N h L V₀ f - S.bottom * dot N f f :=
  le_hasSum (S.sum_diff hN hh hc hf) i (fun j _ => S.diff_nonneg f j)

lemma lower (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band) (hf : Profile f) :
    S.bottom * dot N f f ≤ ShellRadial.energy N h L V₀ f :=
  sub_nonneg.mp ((S.sum_diff hN hh hc hf).nonneg (S.diff_nonneg f))

end Spectrum


end Corner.RadialGround
