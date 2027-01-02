module
public import Proofs.Spectrum.Cut

/-! An infinite list in increasing order, with eigenvalue multiplicities
removed by the Wronskian argument. -/
public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

lemma infinite_index {ι : Type*} (b : HilbertBasis ι ℝ H) : Infinite ι := by
  classical
  let S := fun n : ℕ => Ioc (n:ℝ) (n+1)
  have hm (n) : MeasurableSet (S n) := measurableSet_Ioc
  have hf (n) : volume (S n) ≠ ⊤ := by simp [S]
  let F := fun n => indicatorConstLp 2 (hm n) (hf n) (1 : ℝ)
  have ho : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro i j
    unfold F
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one (hμs := hf i) (hμt := hf j)]
    split
    next h => subst j; simp [S,Real.volume_real_Ioc]
    next h =>
      have hd : S i ∩ S j = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩
        rcases lt_or_gt_of_ne h with h|h
        · have hl : (i:ℝ)+1 ≤ j := by exact_mod_cast h
          linarith
        · have hl : (j:ℝ)+1 ≤ i := by exact_mod_cast h
          linarith
      simp [hd]
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  have := ho.linearIndependent.finite
  exact _root_.not_finite ℕ

lemma enumeration {ι : Type*} [Infinite ι] (l : ι → ℝ)
    (hi : Function.Injective l) (hf : ∀ C, {i | l i ≤ C}.Finite) :
    ∃ e : ℕ ≃ ι, StrictMono (fun i => l (e i)) ∧ Tendsto (fun i => l (e i)) atTop atTop := by
  classical
  let r := fun i => {j | l j ≤ l i}.ncard
  have hr {i j : ι} (hh : l i < l j) : r i < r j :=
    ncard_lt_ncard ⟨fun _ hx => le_trans hx hh.le,fun he => hh.not_ge (he (show l j ≤ l j from le_rfl))⟩
      (hf (l j))
  have inj : Function.Injective r := by
    intro i j he
    apply hi
    exact le_antisymm (le_of_not_gt fun h => (hr h).ne he.symm) (le_of_not_gt fun h => (hr h).ne he)
  let e := Equiv.ofInjective r inj
  let : Infinite (range r) := Infinite.of_injective e e.injective
  let q := Nat.Subtype.orderIsoOfNat (range r)
  let p := q.toEquiv.trans e.symm
  have hp (i : ℕ) : r (p i) = (q i).val := congrArg Subtype.val (e.apply_symm_apply (q i))
  refine ⟨p,?_,?_⟩
  · intro i j hij
    have h : r (p i) < r (p j) := by rw [hp,hp]; exact q.strictMono hij
    change l (p i) < l (p j)
    rcases lt_trichotomy (l (p i)) (l (p j)) with hh|hh|hh
    · exact hh
    · rw [hi hh] at h; exact h.false.elim
    · exact (h.not_ge (hr hh).le).elim
  · rw [tendsto_atTop]
    intro C
    obtain ⟨N,hN⟩ := ((hf C).preimage p.injective.injOn).bddAbove
    filter_upwards [eventually_gt_atTop N] with n hn
    exact le_of_not_gt fun h => hn.not_ge (hN (show n ∈ p ⁻¹' {i | l i ≤ C} from h.le))

lemma weight_exists {V : Line} (h : Confines V) :
    ∃ (A : Weight) (d : ℝ), (∀ t, |t| ≤ A t^2) ∧ ∀ t, 1+A t^2 = 2*V t+d := by
  obtain ⟨d,hd⟩ := h.lower
  let A : Weight := ⟨fun t => Real.sqrt (2*V t+d), ((continuous_const.mul h.hc).add
    continuous_const).sqrt⟩
  have he (t) : A t ^ 2 = 2*V t+d := Real.sq_sqrt ((abs_nonneg _).trans (hd t))
  exact ⟨A,d+1,fun t => (hd _).trans_eq (he t).symm,fun t => by rw [he]; ring⟩

variable {A : Weight} {V : Line} {d : ℝ}

lemma injective {ι : Type*} (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    {u : ι → graph A} (hj : ∀ i, J A (u i) = b i) (he : ∀ i, Eigen (u i) (κ i))
    (hV : Confines V) (hd : ∀ t, 1+A t^2 = 2 * V t + d) : Function.Injective κ := by
  intro i j h
  have hm (k) := ((he k).mode (by rw [hj]; exact b.orthonormal.1 _) hd).1
  have hi := hm i
  rw [h] at hi
  obtain ⟨c,hc⟩ := hi.simple hV (hm j)
  by_contra hn
  have hb (k) : ⇑(b k) =ᵐ[volume] rep (u k) := by rw [← hj]; exact rep_ae _
  have hh : ⟪b i,b j⟫ = 0 := b.orthonormal.2 hn
  rw [inner_ae (hb i) (hb j),hc] at hh
  have he' : (∫ t, (c • rep (u j)) t * rep (u j) t) = c := by
    simp_rw [Pi.smul_apply,smul_eq_mul,mul_assoc,← sq]
    rw [integral_const_mul,((he j).mode (by rw [hj]; exact b.orthonormal.1 _) hd).2,mul_one]
  rw [he'] at hh
  rw [hh,zero_smul] at hc
  exact hi.ne hc

end Tangential.LineForm

