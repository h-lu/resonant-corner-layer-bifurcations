module
public import Resonant.MeanWindow.Near

@[expose] public noncomputable section
namespace Corner.MeanWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

def slot (n : ℕ) (s : Bool) := modeIndex n s - 1

lemma distinct (hn : 0 < n) : slot n false ≠ slot n true := by
  simp [slot,modeIndex,hn.ne']
  omega

lemma injected (hn : 0 < n) (he : slot i σ = slot n τ) : i = n ∧ σ = τ := by
  cases σ <;> cases τ <;> simp [slot,modeIndex,hn.ne'] at * <;> split_ifs at he <;> omega

def members (R : Azimuth.Spectrum v M h) (m : ℕ) (b : ℝ) :=
  (fun j => R.val j + (h*m)^2) ⁻¹' Icc (-b) b

lemma mem_iff (R : Azimuth.Spectrum v M h) :
    i ∈ members R m b ↔ |R.val i + (h*m)^2| ≤ b := abs_le.symm

lemma finite (R : Azimuth.Spectrum v M h) (m : ℕ) (b : ℝ) :
    (members R m b).Finite := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 (R.high.eventually (eventually_gt_atTop b))
  apply (finite_Iio j).subset
  intro i hi
  exact lt_of_not_ge fun he => (hj i he).not_ge ((le_add_of_nonneg_right (sq_nonneg _)).trans hi.2)

lemma indices (R : Azimuth.Spectrum v M h) (hl : LevelLaw v M L c C h) (ha : admissible M m)
    (hn : 0 < n) (hb : ∀ σ, |L h n m σ| ≤ h^3) :
    members R m (h^3) = {slot n false,slot n true} := by
  obtain ⟨p,hp,hc⟩ := hl.2.1 m ha
  have he := (R.count m _ (bddAbove_Icc (a := -(h^3)) (b := h^3))).unique hc
  have hf (σ) : slot n σ ∈ members R m (h^3) := by
    rw [mem_iff]
    change |R.label n m σ| ≤ _
    rw [Azimuth.unique (R.labels n m σ) (hl.1 ..)]
    exact hb σ
  apply Eq.symm
  refine Set.eq_of_subset_of_ncard_le (insert_subset (hf false) (singleton_subset_iff.mpr (hf true))) ?_ (finite ..)
  rw [Set.ncard_pair (distinct hn)]
  exact he.trans_le hp

lemma isolated (R : Azimuth.Spectrum v M h) (hl : LevelLaw v M L c C h) (ha : admissible M m)
    (hn : 0 < n) (hb : ∀ σ, |L h n m σ| ≤ h^3) (hx : |L h i m τ| ≤ h^3) : i = n := by
  have he : slot i τ ∈ members R m (h^3) := by
    rw [mem_iff]
    change |R.label i m τ| ≤ _
    rw [Azimuth.unique (R.labels i m τ) (hl.1 ..)]
    exact hx
  rw [indices R hl ha hn hb] at he
  exact he.elim (fun he => (injected hn he).1) (fun he => (injected hn he).1)

end Corner.MeanWindow
