module
public import Resonant.NormalODE.Form

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace Tangential.LineForm Energy
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {W : Weight} {a b c r s t δ : ℝ}



variable {P U : graph W} {F : H}
lemma ground_node (hv : Calibrated v) (hs : Shift v.lower W δ) :
    ∃ P : graph W, ⇑(J W P) =ᵐ[volume] v.φ ∧ ‖J W P‖ = 1 ∧ Eigen P (δ-v.a) := by
  have hw := (undilated hv.lower).1 _ _ hv.mode
  obtain ⟨P,hP⟩ := represent hs hw.1
  have hh := (Energy.weak_iff hP hs _).mp hw
  rw [show -v.a + δ = δ - v.a by ring] at hh
  exact ⟨P,hP.1,hh⟩

lemma ortho_mem (hu : ⇑F =ᵐ[volume] f) (hp : ⇑(J W P) =ᵐ[volume] g) :
    OrthogonalLine g f ↔ ⟪F,J W P⟫ = 0 := by
  have hi := ((Lp.memLp _).ae_eq hu).integrable_mul ((Lp.memLp _).ae_eq hp)
  rw [inner_ae hu hp]
  exact ⟨fun h => h.2,fun h => ⟨hi,h⟩⟩

lemma ortho_zero (hv : Calibrated v) (h : ShiftedSolve v.lower 0 u v.a)
    (ho : OrthogonalLine v.φ u) : u = 0 := by
  by_contra hn
  obtain ⟨c,_,hc⟩ := normalized_mode h.1 h.2.1 (V := v.lower) (b := -v.a)
    (fun t => by rw [neg_mul]; exact add_eq_zero_iff_eq_neg.mp (h.2.2 t)) hn
  have hi : (∫ s, (fun t => c*u t) s * v.φ s) = 0 := by
    simp only [mul_assoc,integral_const_mul,ho.2,mul_zero]
  rcases hc.eq_or_neg_of_smul hv.mode (hc.transfer.simple hv.lower.confines hv.mode.transfer)
    with e|e
  · rw [e] at hi
    simp only [← sq,hv.mode.2.2.1] at hi
    exact one_ne_zero hi
  · rw [e] at hi
    simp only [Pi.neg_apply,neg_mul,← sq,integral_neg,hv.mode.2.2.1] at hi
    norm_num at hi

lemma ortho_unique (hv : Calibrated v)
    (h : ShiftedSolve v.lower f u v.a) (ho : OrthogonalLine v.φ u)
    (h' : ShiftedSolve v.lower f w v.a) (ho' : OrthogonalLine v.φ w) : u = w := by
  have he := h.sub h'
  rw [sub_self] at he
  apply sub_eq_zero.mp
  refine ortho_zero hv he ?_
  simp only [OrthogonalLine,Pi.sub_apply,sub_mul]
  exact ⟨ho.1.sub ho'.1,by rw [integral_sub ho.1 ho'.1,ho.2,ho'.2,sub_zero]⟩

lemma form_perp (hn : ‖J W P‖ = 1) (he : Eigen P c)
    (hu : form W c (J W P) U = jdual W F) (hf : ⟪F,J W P⟫ = 0) :
    ⟪J W P,J W U⟫ = 0 := by
  have hp := pairing c (J W P) U P
  rw [hu,jdual_eq,hf,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,
    real_inner_comm P U,real_inner_comm (J W P) (J W U),he,sub_self,zero_add] at hp
  exact hp.symm

lemma ground_inv (hv : Calibrated v) (hs : Shift v.lower W δ)
    (hp : ⇑(J W P) =ᵐ[volume] v.φ) (hn : ‖J W P‖ = 1) (he : Eigen P (δ-v.a)) :
    (form W (δ-v.a) (J W P)).IsInvertible := by
  refine form_inv hs fun U hu => ?_
  have hh : form W (δ-v.a) (J W P) U = jdual W 0 := by rwa [map_zero]
  have hz := form_perp hn he hh (inner_zero_left _)
  have hc := cert hh hz
  have hd := (hc.classical hs (f := 0) continuous_zero (Lp.coeFn_zero _ _ _)).1
  have h0 := ortho_zero hv hd ((ortho_mem (rep_ae U) hp).mpr (by rw [real_inner_comm]; exact hz))
  have hJ : J W U = 0 := by
    apply Lp.ext
    exact (rep_ae U).trans (h0.symm ▸ (Lp.coeFn_zero _ _ _).symm)
  have ht := hc U
  rw [hJ,inner_zero_left,mul_zero,sub_zero] at ht
  exact inner_self_eq_zero.mp ht


end Corner.NormalODE

