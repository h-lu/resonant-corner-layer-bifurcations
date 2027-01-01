module
public import Resonant.Outside.Inverse
public import Corner.Actual

/-! The real space of continuous functions on the closed physical
domain. The embedding and all pairings use the original volume. -/
@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}

structure Base (N : ℕ) where
  d : Data N
  ok : Geometry d

instance (B : Base N) : CompactSpace (↥B.d.closed) := isCompact_iff_compactSpace.mp B.ok.compact

abbrev X (B : Base N) := C(↥B.d.closed,ℝ)
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}

def res (B : Base N) {f : Field N} (hf : ContinuousOn f B.d.closed) : X B :=
  ⟨B.d.closed.domRestrict f,hf.domRestrict⟩

@[simp] lemma res_apply (B : Base N) (hf : ContinuousOn f B.d.closed) (x : B.d.closed) :
    res B hf x = f x := rfl

def extn (u : X B) (x : E N) : ℝ := by
  classical
  exact if h : x ∈ B.d.closed then u ⟨x,h⟩ else 0

lemma extn_eq (u : X B) (hx : x ∈ B.d.closed) : extn u x = u ⟨x,hx⟩ :=
  dite_eq_left hx

@[simp] lemma extn_apply (u : X B) (x : B.d.closed) : extn u x = u x := extn_eq u x.2

lemma extn_cont (u : X B) : ContinuousOn (extn u) B.d.closed := by
  rw [continuousOn_iff_continuous_domRestrict]
  simpa [Set.domRestrict_def] using u.continuous

lemma extn_norm (u : X B) (x : E N) : ‖extn u x‖ ≤ ‖u‖ := by
  by_cases hx : x ∈ B.d.closed
  · rw [extn_eq _ hx]; exact u.norm_coe_le_norm _
  · simp [extn,hx]

lemma res_ext (u : X B) : res B (extn_cont u) = u := by ext; simp

lemma ext_res (B : Base N) (hf : ContinuousOn f B.d.closed) : Same B.d (extn (res B hf)) f :=
  fun _ hx => extn_eq _ hx

lemma extn_ae (B : Base N) (hf : ContinuousOn f B.d.closed) :
    extn (res B hf) =ᵐ[volume.restrict B.d.Ω] f :=
  (ae_restrict_mem B.ok.isOpen.measurableSet).mono fun _ hx => ext_res B hf (subset_closure hx)

lemma mem (u : X B) : MemLp (extn u) 2 (volume.restrict B.d.Ω) :=
  mem_of_continuous B.ok (extn_cont u)

def into (u : X B) : H B.d := (mem u).toLp _

lemma into_eq (u : X B) : ⇑(into u) =ᵐ[volume.restrict B.d.Ω] extn u := (mem u).coeFn_toLp

lemma into_res (B : Base N) (hf : ContinuousOn f B.d.closed) :
    ⇑(into (res B hf)) =ᵐ[volume.restrict B.d.Ω] f := (into_eq _).trans (extn_ae B hf)

lemma into_inj (B : Base N) : Function.Injective (into (B := B)) := by
  intro u v h
  have hu := into_eq u
  rw [h] at hu
  have he := eq_closed B.ok (extn_cont u) (extn_cont v) (hu.symm.trans (into_eq _))
  ext x
  simpa using he x.2

def emb (B : Base N) : X B →L[ℝ] H B.d :=
  LinearMap.mkContinuous
    { toFun := into
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [into_eq u,into_eq v,into_eq (u+v),Lp.coeFn_add (into u) (into v),
          ae_restrict_mem B.ok.isOpen.measurableSet] with x hu hv hsum hsum' hx
        refine hsum.trans (Eq.trans ?_ hsum'.symm)
        rw [Pi.add_apply,hu,hv,extn_eq _ (subset_closure hx),extn_eq _ (subset_closure hx),extn_eq _ (subset_closure hx)]
        rfl
      map_smul' := by
        intro a u
        apply Lp.ext
        change ⇑(into (a • u)) =ᵐ[_] ⇑(a • into u)
        filter_upwards [into_eq u,into_eq (a • u),Lp.coeFn_smul a (into u),
          ae_restrict_mem B.ok.isOpen.measurableSet] with x hu hs hs' hx
        simp [hs,hs',hu,extn_eq _ (subset_closure hx)] }
    ‖into (1 : X B)‖ (by
      intro u
      rw [mul_comm]
      apply Lp.norm_le_mul_norm_of_ae_le_mul (f := into u)
      filter_upwards [into_eq u, into_eq (1 : X B),
        ae_restrict_mem B.ok.isOpen.measurableSet] with x hu hv hx
      rw [hu,hv,extn_eq 1 (subset_closure hx),ContinuousMap.one_apply,norm_one,mul_one]
      exact extn_norm _ _)

lemma emb_eq (u : X B) : ⇑(emb B u) =ᵐ[volume.restrict B.d.Ω] extn u := into_eq u

lemma emb_inj (B : Base N) : Function.Injective (emb B) := into_inj B

def pair (B : Base N) : X B →L[ℝ] X B →L[ℝ] ℝ :=
  dotPair.bilinearComp (emb B) (emb B)

lemma pair_inner (u v : X B) : pair B u v = ⟪emb B u,emb B v⟫ := rfl

lemma pair_field (u v : X B) : pair B u v = Pairing B.d (extn u) (extn v) :=
  inner_ae (emb_eq u) (emb_eq v)

lemma pair_res (B : Base N) (hf : ContinuousOn f B.d.closed) (hg : ContinuousOn g B.d.closed) :
    pair B (res B hf) (res B hg) = Pairing B.d f g := inner_ae (into_res B hf) (into_res B hg)

lemma pair_comm (u v : X B) : pair B u v = pair B v u := by rw [pair_inner,pair_inner,real_inner_comm]

lemma pair_self (u : X B) : pair B u u = ‖emb B u‖^2 := by rw [pair_inner,real_inner_self_eq_norm_sq]

lemma pair_pos (hu : u ≠ 0) : 0 < pair B u u := by
  rw [pair_self]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hu (emb_inj B (h.trans (map_zero _).symm))))

lemma pair_mul (u v w : X B) : pair B (u*v) w = pair B v (u*w) := by
  rw [pair_field,pair_field]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with x hx
  simp only [extn_eq _ (subset_closure hx),ContinuousMap.mul_apply]
  ring

end Corner.Folds
