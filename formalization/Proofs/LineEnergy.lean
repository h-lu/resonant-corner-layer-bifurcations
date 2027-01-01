module
public import Proofs.Tail

/-! Energy and initial-value uniqueness for bounded positive line deficits. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set
open scoped Topology

lemma anti_tendsto_nonneg {f : Line} {a : ℝ} (ha : AntitoneOn f (Ici a))
    (hl : Tendsto f atTop (𝓝 0)) (s : ℝ) (hs : a ≤ s) : 0 ≤ f s :=
  le_of_tendsto hl ((eventually_ge_atTop s).mono fun _ ht => ha hs (hs.trans ht) ht)

lemma strictAnti_tendsto_pos {f : Line} {a : ℝ} (ha : StrictAntiOn f (Ici a))
    (hl : Tendsto f atTop (𝓝 0)) (s : ℝ) (hs : a ≤ s) : 0 < f s := by
  have h : s < s+1 := by linarith
  exact (anti_tendsto_nonneg ha.antitoneOn hl _ (hs.trans h.le)).trans_lt
    (ha hs (hs.trans h.le) h)

def lineEnergy (V w : Line) (t : ℝ) := deriv w t ^ 2 / 2 - V t * w t ^ 2 + w t ^ 3 / 3

namespace LineDeficit
variable {V w : Line} (h : LineDeficit V w) (hV : IsUpper V)
include h hV
lemma dEnergy (t : ℝ) : HasDerivAt (lineEnergy V w) (-deriv V t * w t^2) t := by
  have hu := h.du t
  have hv := (hV.matched.1.differentiable (by decide) t).hasDerivAt
  have hh := ((((h.dd t).pow 2).div_const 2).sub (hv.mul (hu.pow 2))).add
    ((hu.pow 3).div_const 3)
  convert hh using 1
  · rfl
  · simp only [Pi.pow_apply]; ring

lemma vanish_energy : Tendsto (lineEnergy V w) atTop (𝓝 0) := by
  have h1 := h.vanish hV
  have h2 := h.vanish_deriv hV
  have h3 := h.vanish_mul hV
  have ht : Tendsto (fun t => V t * w t ^ 2) atTop (𝓝 0) := by
    simpa [sq,mul_assoc] using h3.mul h1
  unfold lineEnergy; simpa using (((h2.pow 2).div_const 2).sub ht).add ((h1.pow 3).div_const 3)

lemma energy_pos (s : ℝ) (hs : 0 ≤ s) : 0 < lineEnergy V w s := by
  refine strictAnti_tendsto_pos (a := 0) ?_ (h.vanish_energy hV) _ hs
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (h.dEnergy hV t).continuousAt.continuousWithinAt) (fun t ht => ?_)
  rw [interior_Ici] at ht
  rw [(h.dEnergy hV t).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hV.increasing _ ht)) (pow_pos (h.pos _) _)

lemma at_critical {t : ℝ} (ht : 0 ≤ t) (he : deriv w t = 0) : 3*V t < w t := by
  have hp := h.energy_pos hV t ht
  rw [lineEnergy,he] at hp
  by_contra! hle
  nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg (w t))]

lemma drop {t : ℝ} (ht : 0 ≤ t) (he : deriv w t = 0) : (2*V t - w t)*w t < 0 :=
  mul_neg_of_neg_of_pos (by linarith [h.at_critical hV ht he,hV.pos t]) (h.pos t)

lemma decreasing {s : ℝ} (hs : 0 ≤ s) (hs' : deriv w s ≤ 0) (t : ℝ) (ht : s ≤ t) :
    deriv w t ≤ 0 := by
  refine barrier_nonpos ht h.deriv_cont hs' (fun x hx he => ?_)
  exact ⟨_,h.dd x,h.drop hV (hs.trans hx.1) he⟩

lemma strict_decreasing (hz : deriv w 0 = 0) (s : ℝ) (hs : 0 < s) : deriv w s < 0 := by
  refine (h.decreasing hV le_rfl hz.le _ hs.le).lt_of_ne fun he => ?_
  have hm : IsLocalMax (deriv w) s :=
    (eventually_gt_nhds hs).mono fun t ht => (h.decreasing hV le_rfl hz.le t ht.le).trans he.ge
  exact (h.drop hV hs.le he).ne (hm.hasDerivAt_eq_zero (h.dd s))

lemma initial_unique {u : Line} (hu : LineDeficit V u)
    {t : ℝ} (ht : w t = u t) (ht' : deriv w t = deriv u t) : w = u := by
  obtain ⟨B,hB⟩ := h.bd
  obtain ⟨D,hD⟩ := hu.bd
  let R := max B D
  let d : Shot := ⟨fun s => 2*V s,continuous_const.mul hV.continuous,-1,R,
    ((h.pos 0).le.trans (hB 0)).trans (le_max_left _ _),0⟩
  let pair (x : Line) (s : ℝ) := (x s,deriv x s)
  have aux (x : Line) (hx : LineDeficit V x) (hm : ∀ t, x t ≤ R) :
      ∀ s ∈ (univ : Set ℝ), HasDerivAt (pair x) (d.field s (pair x s)) s := by
    intro s _
    change HasDerivAt _ (deriv x s, (2*V s + -1 * clip R (x s))*clip R (x s)) s
    rw [clip_eq (hx.pos _).le (hm _),neg_one_mul,← sub_eq_add_neg]
    exact (hx.du s).prodMk (hx.dd s)
  have he := d.lip.unique ordConnected_univ (aux w h (fun s => (hB s).trans (le_max_left _ _)))
    (aux u hu (fun s => (hD s).trans (le_max_right _ _))) (mem_univ t) (Prod.ext ht ht')
  exact funext fun s => congrArg Prod.fst (he (mem_univ s))

end LineDeficit
end Tangential

