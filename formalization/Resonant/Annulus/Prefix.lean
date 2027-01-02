module
public import Resonant.Annulus.Variation
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

open Physical Outside

def prefixOf (i : ℕ) (u : Controls) : Controls := fun j => if j < i then u j else 0

lemma prefix_box (hu : Box u) (i : ℕ) : Box (prefixOf i u) := by
  intro j
  unfold prefixOf
  split
  · apply hu
  · simp

lemma prefix_move (i : ℕ) (u w : Controls) (t : ℝ) :
    prefixOf i (move u w t) = move (prefixOf i u) (prefixOf i w) t := by
  funext j
  by_cases h : j < i <;> simp [move,prefixOf,h]

lemma prefix_eq (p : Pulses N) (u : Controls) (i : ℕ) :
    total p (prefixOf i u) = prior p u i := by
  funext x
  rw [total,prior,Finset.sum_apply,tsum_eq_sum (s := Finset.range i)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Pulses.term,prefixOf,ite_eq_left (Finset.mem_range.mp hj)]
  intro j hj
  simp [Pulses.term,prefixOf,Finset.mem_range.not.mp hj]

lemma earlier_eq (p : Pulses N) (d : Data N) (u : Controls) (i : ℕ) :
    p.earlier d u i = p.dataAt d (prefixOf i u) := by
  change d.mean (d.p + prior p u i) = d.mean (d.p + total p (prefixOf i u))
  rw [prefix_eq]

lemma prior_mem (p : Pulses N) (d : Data N) (hu : Box u) (i : ℕ) :
    p.earlier d u i ∈ dataSet p d ∧ (p.earlier d u i).p - d.p ∈ directions p d :=
  ⟨⟨_,prefix_box hu i,(earlier_eq p d _ _).symm⟩,⟨_,prefix_box hu i,by rw [earlier_eq]⟩⟩

lemma Terms.earlier_line (q : Terms p) (d : Data N) (hu : Box u) (hw : Box w)
    (i : ℕ) (t : ℝ) :
    p.earlier d (move u w t) i =
      vary (p.earlier d u i) ((p.earlier d w i).p - d.p) t := by
  simp only [earlier_eq,prefix_move]
  exact q.line d (prefix_box hu i) (prefix_box hw i) t

lemma tail_outside (hf : PulseFamily d D U γ ρ Y p) (hu : Box u) (i : ℕ) :
    EqOn (tail p u i) 0 (d.closed \ d.tube D (Ioo 0 ρ)) := by
  rw [← diff_mean p d,earlier_eq]
  intro x hx
  rw [Pi.sub_apply,(hf.2.2.1 u hu).2.2.2 hx,(hf.2.2.1 _ (prefix_box hu i)).2.2.2 hx,sub_self]
  rfl

lemma Terms.tail_neumann (q : Terms p) (hd : Geometry d) (hl : Label d D)
    (hr : ρ < d.r₀) (hf : PulseFamily d D U γ ρ Y p) (hu : Box u) (i : ℕ) :
    Neumann d (tail p u i) := by
  let O := {x | d.r₀ < infDist x d.surface}
  have ho : IsOpen O := isOpen_lt continuous_const (continuous_infDist_pt _)
  have hs : EqOn (tail p u i) 0 (O ∩ d.Ω) := by
    rintro x ⟨hx,hx'⟩
    apply tail_outside hf hu i
    refine ⟨subset_closure hx',?_⟩
    rintro ⟨y,hy,t,ht,rfl⟩
    have hz := (infDist_le_dist_of_mem (x := d.atR y t) (hl.1 hy)).trans_eq
      (tube_distance hd (hl.1 hy) t)
    rw [abs_of_pos ht.1] at hz
    exact (not_lt.mpr hz) ((ht.2.trans hr).trans hx)
  have he : EqOn (fderiv ℝ (tail p u i)) (fderiv ℝ (0 : Field N)) (O ∩ d.Ω) :=
    fun _ hx => (hs.eventuallyEq_of_mem ((ho.inter hd.isOpen).mem_nhds hx)).fderiv_eq
  intro x hx ν _
  obtain ⟨T⟩ := collar hd
  have hx' : x ∈ O := lt_of_lt_of_le T.radius (le_of_not_gt fun ht =>
    (show x ∉ d.Ω by rw [hd.isOpen.frontier_eq] at hx; exact hx.2) (T.local_info _ ht).1)
  have hj := he.closure ((q.tail_reg hu i).continuous_fderiv (by simp))
    (contDiff_const.continuous_fderiv (by simp : (1:ℕ∞ω) ≠ 0))
    (ho.inter_closure ⟨hx',frontier_subset_closure hx⟩)
  rw [hj]
  simp


end Corner.Annulus
