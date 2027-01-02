module
public import Corner.Endpoint

@[expose] public noncomputable section
namespace Corner.PhaseCount
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
variable {q : E k → ℝ} {i : Fin k} {j₀ : Fin 3} {P : PhaseEnergy}

lemma pos : 0 < period := by unfold period; positivity

def axis (i : Fin k) := EuclideanSpace.single i (period:ℝ)

def lattice (k : ℕ) (q : E k → ℝ) := ∀ i, Function.Periodic q (axis i)

structure Energy (q : E k → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  periods : lattice k q

def cell (k : ℕ) := {x : E k | ∀ i, x i ∈ Ico 0 period}
def box (k : ℕ) := {x : E k | ∀ i, x i ∈ Icc 0 period}
def crit (q : E k → ℝ) := {x ∈ cell k | gradient q x = 0}

lemma cell_sub : cell k ⊆ box k := fun _ h i => Ico_subset_Icc_self (h i)

lemma compact_box : IsCompact (box k) := by
  have h : IsCompact {x : Fin k → ℝ | ∀ i, x i ∈ Icc 0 period} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have he : box k = WithLp.toLp 2 '' {x : Fin k → ℝ | ∀ i, x i ∈ Icc 0 period} := by
    ext x
    exact ⟨fun hx => ⟨x.ofLp,hx,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩
  rw [he]
  exact h.image (PiLp.continuous_toLp 2 _)

def turn (t : ℝ) := toIcoMod pos 0 t

def rep (x : E k) : E k := WithLp.toLp 2 (fun i => turn (x i))

lemma rep_mem (x : E k) : rep x ∈ cell k := fun _ => toIcoMod_mem_Ico' pos _

lemma turn_eq (ht : t ∈ Ico 0 period) : turn t = t :=
  (toIcoMod_eq_self pos).mpr (by simpa using ht)

lemma unwrap (x : E k) :
    x - rep x = ∑ i, toIcoDiv pos 0 (x i) • axis i := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · change x j - turn (x j) = toIcoDiv pos 0 (x j) • (axis j j)
    simp [axis,turn]
  · intro i _ hi
    simp [axis,Ne.symm hi]
  · simp

lemma shifts {Y : Type} {Q : E k → Y} (hq : ∀ i, Function.Periodic Q (axis i))
    (m : Fin k → ℤ) (D : Finset (Fin k)) :
    Function.Periodic Q (∑ i ∈ D, m i • axis i) := by
  induction D using Finset.induction_on with
  | empty => intro x; simp
  | @insert i D hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hq i).zsmul _).add_period ih

lemma wrap (hp : lattice k q) (x : E k) : q (rep x) = q x := by
  have h := shifts hp (fun i => toIcoDiv pos 0 (x i)) Finset.univ
  rw [← unwrap] at h
  simpa using (h (rep x)).symm

lemma lift_periodic (hp : lattice k q) (i : Fin k) :
    Function.Periodic (gradient q) (axis i) := by
  intro x
  unfold gradient
  rw [← fderiv_comp_add_right,show (fun z => q (z + axis i)) = q from funext (hp i)]

lemma gradient_rep (hp : lattice k q) (x : E k) : gradient q (rep x) = gradient q x := by
  have h := shifts (lift_periodic hp) (fun i => toIcoDiv pos 0 (x i)) Finset.univ
  rw [← unwrap] at h
  simpa using (h (rep x)).symm

end Corner.PhaseCount
