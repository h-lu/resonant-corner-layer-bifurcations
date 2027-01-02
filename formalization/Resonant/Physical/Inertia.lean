module
public import Resonant.Physical.Expansion
public import TauCeti.Analysis.InnerProductSpace.Variational.MinMax

/-! Signs of the ordered eigenvalues are independent of both positive
weights. The comparison takes place on the common H¹ form domain. -/
public noncomputable section
namespace Corner.Physical.Expansion
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {N : ℕ} {d : Data N} {b b' : Field N} {U : Family N} {h a : ℝ} {c c' : Line}
  {s : Setup d U h b c} {t : Setup d U h b' c'} (A : Expansion s) (D : Expansion t)

lemma shifted (a : ℝ) (j) (v) : s.B a (A.vec j) v = (A.val j + a) * ⟪s.K (A.vec j),s.K v⟫ :=
  (s.eigen_iff a).mp (A.eig j) v

lemma minmax (k : ℕ) :
    IsLeast {L : ℝ | ∃ W : Submodule ℝ (Space s.geom), k+1 ≤ Module.finrank ℝ W ∧
      ∀ v ∈ W, c h * s.Q v v ≤ L * ‖s.K v‖^2} (A.val k) := by
  obtain ⟨a,ha⟩ := s.shift_exists
  have hn (v) : 0 ≤ s.B a v v := by
    obtain ⟨C,hC,h⟩ := s.coercive ha
    exact le_trans (by positivity) (h v)
  have hm : Monotone (fun i => A.val i + a) := fun _ _ hij => add_le_add (A.mono hij) le_rfl
  have he := TauCeti.isLeast_minMax_of_hilbertBasis (B := (s.B a).toLinearMap₁₂)
    (J := s.K.toLinearMap) (s.B_symm _) hn A.basis hm A.image (A.shifted a) k
  have hr (W : Submodule ℝ (Space s.geom)) :
      Module.finrank ℝ W = Module.finrank ℝ (W.map s.K.toLinearMap) :=
    (Submodule.equivMapOfInjective s.K.toLinearMap s.K_inj W).finrank_eq
  have hiff (L : ℝ) (v : Space s.geom) :
      (s.B a).toLinearMap₁₂ v v ≤ (L+a)*‖s.K.toLinearMap v‖^2 ↔
        c h * s.Q v v ≤ L * ‖s.K v‖^2 := by
    change s.B a v v ≤ (L+a)*‖s.K v‖^2 ↔ _
    rw [s.B_apply,real_inner_self_eq_norm_sq,add_mul,add_le_add_iff_right]
  constructor
  · obtain ⟨W,hW,h⟩ := he.1
    exact ⟨W,hW.trans_eq (hr W).symm,fun v hv => (hiff _ _).mp (h v hv)⟩
  · rintro L ⟨W,hW,h⟩
    have hh : A.val k + a ≤ L + a :=
      he.2 (show ∃ W : Submodule ℝ (Space s.geom), k+1 ≤ Module.finrank ℝ (W.map s.K.toLinearMap) ∧
        ∀ v ∈ W, (s.B a).toLinearMap₁₂ v v ≤ (L+a)*‖s.K.toLinearMap v‖^2 from
        ⟨W,hW.trans_eq (hr W),fun v hv => (hiff _ _).mpr (h v hv)⟩)
    exact le_of_add_le_add_right hh

lemma cross (k : ℕ) :
    ∃ v : Space s.geom, v ≠ 0 ∧
      D.val k * ‖t.K v‖^2 ≤ c' h * s.Q v v ∧ c h * s.Q v v ≤ A.val k * ‖s.K v‖^2 := by
  obtain ⟨W,hW,h⟩ := (A.minmax k).1
  obtain ⟨a,ha⟩ := t.shift_exists
  have hn (v) : 0 ≤ t.B a v v := by
    obtain ⟨C,hC,h⟩ := t.coercive ha
    exact le_trans (by positivity) (h v)
  have hm : Monotone (fun i => D.val i + a) := fun _ _ hij => add_le_add (D.mono hij) le_rfl
  have hr : k+1 ≤ Module.finrank ℝ (W.map t.K.toLinearMap) :=
    hW.trans_eq (Submodule.equivMapOfInjective t.K.toLinearMap t.K_inj W).finrank_eq
  obtain ⟨v,hv,hv',hv''⟩ := TauCeti.exists_mem_apply_ne_zero_mul_norm_sq_le_apply_self
    (B := (t.B a).toLinearMap₁₂) (J := t.K.toLinearMap) (t.B_symm _) hn D.basis hm D.image
    (D.shifted a) hr
  refine ⟨v,fun he => hv' (he ▸ map_zero _),?_,h v hv⟩
  change (D.val k+a)*‖t.K v‖^2 ≤ t.B a v v at hv''
  rw [t.B_apply,real_inner_self_eq_norm_sq,add_mul,add_le_add_iff_right] at hv''
  exact hv''

lemma neg_le (k) (hneg : A.val k < 0) : D.val k < 0 := by
  obtain ⟨v,hv,h₁,h₂⟩ := A.cross D k
  have hn := norm_pos_iff.mpr (show s.K v ≠ 0 from
    fun h => hv (s.K_inj (h.trans (map_zero s.K).symm)))
  have hp := h₂.trans_lt (mul_neg_of_neg_of_pos hneg (sq_pos_of_pos hn))
  have hq : s.Q v v < 0 := neg_of_mul_neg_right hp s.cp.le
  exact neg_of_mul_neg_left (h₁.trans_lt (mul_neg_of_pos_of_neg t.cp hq)) (sq_nonneg _)

lemma nonpos_le (k) (hn : A.val k ≤ 0) : D.val k ≤ 0 := by
  obtain ⟨v,hv,h₁,h₂⟩ := A.cross D k
  have hp := h₂.trans (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))
  have hq : s.Q v v ≤ 0 := nonpos_of_mul_nonpos_right hp s.cp
  have hk := norm_pos_iff.mpr (show t.K v ≠ 0 from
    fun h => hv (t.K_inj (h.trans (map_zero t.K).symm)))
  exact nonpos_of_mul_nonpos_left (h₁.trans (mul_nonpos_of_nonneg_of_nonpos t.cp.le hq))
    (sq_pos_of_pos hk)

lemma neg_eq : A.val ⁻¹' Iio 0 = D.val ⁻¹' Iio 0 :=
  Set.ext fun k => ⟨A.neg_le D k,D.neg_le A k⟩

lemma zero_eq : A.val ⁻¹' {0} = D.val ⁻¹' {0} := by
  ext k
  simp only [mem_preimage,mem_singleton_iff]
  constructor
  · intro h
    exact le_antisymm (A.nonpos_le D k h.le) (not_lt.mp fun hn => (D.neg_le A k hn).ne h)
  · intro h
    exact le_antisymm (D.nonpos_le A k h.le) (not_lt.mp fun hn => (A.neg_le D k hn).ne h)

end Corner.Physical.Expansion
