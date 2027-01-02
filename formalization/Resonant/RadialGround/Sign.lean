module
public import Resonant.RadialGround.Smoothing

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

lemma dot_right (N : ℕ) (he : EqOn g u band) (f : Line) : dot N f g = dot N f u := by
  exact rad_congr N fun _ hr => congrArg (f _ * ·) (he (inner_band hr))

namespace Spectrum
variable (S : Spectrum N h L V₀)

lemma abs_orth (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : UnitState N h L V₀ S.bottom f) (hi : S.bottom < S.val j) :
    dot N (fun r => |f r|) (S.vec j) = 0 := by
  let C := radialInt N (potential L V₀) - S.bottom * radialInt N 1
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun a : ℝ => a^2*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.pow 2).mul_const C
  have hp := sm_pair N hf.toProfile (S.eqn j).cont
  have he : (S.val j - S.bottom)*dot N (fun r => |f r|) (S.vec j)^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((hp.pow 2).const_mul _) ht
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    apply (S.defect hN hh hc (sm_profile ha' hf.toProfile) j).trans
    rw [sm_mass _ _ hf.toProfile,show dot N f f = 1 from hf.unit]
    have hu := sm_energy hN hh hc ha' hf.toProfile L
    rw [hf.energy_eq] at hu
    unfold C
    linear_combination hu
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right he
    (sub_pos.mpr hi)) (sq_nonneg _))

lemma orth (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Channel N h L V₀ μ f) (hne : μ ≠ S.val j) : dot N f (S.vec j) = 0 := by
  have he := radial_symmetric hN hh hc hf.toProfile (S.eqn j).toProfile L
  rw [hf.pair,(S.eqn j).pair,mul_comm (S.vec j)] at he
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he))).resolve_left
    (sub_ne_zero.mpr hne)

lemma abs_multiple (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : UnitState N h L V₀ S.bottom f) :
    ∃ a : ℝ, ∀ r ∈ band, |f r| = a * f r := by
  let g := fun r => |f r|
  let a := dot N g f
  have hg : ContinuousOn g band := hf.cont.abs
  have ha : ContinuousOn (a • f) band := continuousOn_const.smul hf.cont
  have he : EqOn (g - a • f) 0 band := by
    apply S.total (hg.sub ha)
    intro i
    rw [dot_sub N hg ha (S.eqn i).cont,dot_smul]
    by_cases hi : S.Active i
    · rcases (S.minimal hi).eq_or_lt with h|h
      · have hu := S.eqn i
        rw [← h] at hu
        obtain ⟨c,hc⟩ := proportional hf hu hh hc
        rw [dot_right N hc,dot_right N hc,dot_comm N g,dot_comm N f,dot_smul,dot_smul,
          show dot N f f = 1 from hf.unit,dot_comm N f g]
        unfold a
        ring
      · rw [show dot N g (S.vec i) = 0 from S.abs_orth hN hh hc hf h,
          S.orth hN hh hc hf.toChannel h.ne,mul_zero,sub_self]
    rw [S.inactive hi,S.inactive hi,mul_zero,sub_self]
  exact ⟨a,fun r hr => sub_eq_zero.mp (he hr)⟩

end Spectrum


end Corner.RadialGround
