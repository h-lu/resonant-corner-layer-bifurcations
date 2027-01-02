module
public import Resonant.Meridian.Harmonics

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}


structure Ladder where
  potential : Line
  valid : Matched potential
  lam : ℕ → ℝ
  φ : ℕ → Line
  ordered : Monotone lam
  high : Tendsto lam atTop atTop
  mode : ∀ i, LineMode potential (lam i) (φ i)
  orth : ∀ i j, i ≠ j → (∫ s, φ i s * φ j s) = 0
  approx : ∀ f : Line, MemLp f 2 volume → ∀ ε > (0 : ℝ), ∃ n : ℕ, ∃ a : Fin n → ℝ,
      (∫ s, (f s - ∑ i, a i*φ i.val s)^2) < ε^2

theorem ladder (hF : Matched F) : ∃ L : Ladder, L.potential = F := by
  obtain ⟨_,_,l,u,hl,ht,hu,ho,ha⟩ := Energy.undilated hF
  exact ⟨⟨F,hF,l,u,hl,ht,hu,ho,ha⟩,rfl⟩

namespace Ladder

variable (L : Ladder)

lemma smooth (i : ℕ) : ContDiff ℝ ∞ (L.φ i) := (L.mode i).smooth L.valid
lemma tail (i : ℕ) : Tail (L.φ i) := (L.mode i).tail L.valid

lemma mem (i : ℕ) : MemLp (L.φ i) 2 volume :=
  (memLp_two_iff_integrable_sq (L.smooth i).continuous.aestronglyMeasurable).mpr (L.mode i).2.1

lemma normal (i j : ℕ) : (∫ s, L.φ i s * L.φ j s) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    simpa only [sq] using (L.mode i).2.2.1
  · exact L.orth i j h

lemma total_real (hF : MemLp F 2 volume) (ho : ∀ i, (∫ s, L.φ i s * F s) = 0) :
    F =ᵐ[volume] 0 := by
  have h₀ : (∫ s, F s ^ 2) = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (integral_nonneg (μ := volume) (fun x => sq_nonneg (F x))) (Ne.symm hn)
    obtain ⟨n,u,hu⟩ := L.approx F hF _ (Real.sqrt_pos.2 hp)
    rw [Real.sq_sqrt hp.le] at hu
    let g : Line := fun s => ∑ i, u i*L.φ i.val s
    have hg : MemLp g 2 volume :=
      memLp_finsetSum _ fun i _ => (L.mem i.val).const_mul (u i)
    have hz : (∫ s, g s * F s) = 0 := by
      simp only [g,Finset.sum_mul,mul_assoc]
      rw [integral_finsetSum]
      · simp only [integral_const_mul,ho,mul_zero,Finset.sum_const_zero]
      · exact fun i _ => ((L.mem i.val).integrable_mul hF).const_mul (u i)
    have he (s : ℝ) : (F s - g s)^2 = F s^2 + g s^2 - 2 * (g s * F s) := by ring
    change (∫ s, (F s - g s)^2) < _ at hu
    simp_rw [he] at hu
    rw [integral_sub,integral_add hF.integrable_sq hg.integrable_sq,
      integral_const_mul,hz,mul_zero,sub_zero] at hu
    · exact (not_lt_of_ge (le_add_of_nonneg_right (integral_nonneg (fun s => sq_nonneg (g s))))) hu
    · exact hF.integrable_sq.add hg.integrable_sq
    · exact (hg.integrable_mul hF).const_mul 2
  have ha := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (F s)) hF.integrable_sq).mp h₀
  simpa only [Pi.zero_apply,EventuallyEq,sq_eq_zero_iff] using ha

end Ladder



lemma Ladder.total (L : Ladder) (hd : MemLp d 2 volume)
    (ho : ∀ i, (∫ s, (L.φ i s:ℂ) * d s) = 0) : d =ᵐ[volume] 0 := by
  have hi (i : ℕ) : Integrable (fun s => (L.φ i s:ℂ) * d s) :=
    ((L.mem i).ofReal (K := ℂ)).integrable_mul hd
  have hr : (fun s => (d s).re) =ᵐ[volume] 0 := by
    apply L.total_real hd.re
    intro i
    have h := integral_re (hi i)
    rw [ho] at h
    change (∫ s, ((L.φ i s:ℂ) * d s).re) = (0:ℂ).re at h
    simpa using h
  have hi' : (fun s => (d s).im) =ᵐ[volume] 0 := by
    apply L.total_real hd.im
    intro i
    have h := integral_im (hi i)
    rw [ho] at h
    change (∫ s, ((L.φ i s:ℂ) * d s).im) = (0:ℂ).im at h
    simpa using h
  filter_upwards [hr,hi'] with s hs ht
  exact Complex.ext hs ht


end Corner.Meridian
