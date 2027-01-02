module
public import Resonant.LineSpectrum
public import TauCeti.Analysis.InnerProductSpace.Variational.Fredholm

/-! The compactly perturbed line problem on the genuine energy domain.
The graph shift is removed algebraically before interpreting the PDE. -/
@[expose] public noncomputable section
namespace Corner.Energy
open MeasureTheory Filter Topology Set Tangential.LineForm
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false

variable {W : Weight} {V f : Line} {d b k : ℝ}

def Forced (u : graph W) (k : ℝ) (F : H) :=
  ∀ v : graph W, ⟪u,v⟫ - k * ⟪J W u,J W v⟫ = ⟪F,J W v⟫

lemma no_eigen (hs : Shift V W d) (hn : ¬ ∃ w, LineMode V (-b) w) {u : graph W}
    (he : Eigen u (d-b)) : u = 0 := by
  by_cases hz : J W u = 0
  · have h := he u
    rw [hz,inner_zero_left,mul_zero] at h
    exact inner_self_eq_zero.mp h
  let c := ‖J W u‖⁻¹
  have hc : ‖J W (c • u)‖ = 1 := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < c from
      inv_pos.mpr (norm_pos_iff.mpr hz)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hh : Eigen (c • u) (d-b) := by
    intro v
    rw [show ⟪c • u,v⟫ = c * ⟪u,v⟫ from real_inner_smul_left u v c,
        map_smul,real_inner_smul_left,he]
    ring
  have hu := hh.mode hc hs.equation
  rw [sub_right_comm,sub_self,zero_sub] at hu
  exact (hn ⟨_,mode_of_transfer hu.1 hu.2⟩).elim

lemma inverse (hs : Shift V W d) (hn : ¬ ∃ w, LineMode V (-b) w) (F : H) :
    ∃! u : graph W, Forced u (d-b) F := by
  let B : graph W →L[ℝ] graph W →L[ℝ] ℝ := innerSL ℝ (E := graph W)
  have hc : IsCoercive B := by
    refine ⟨1,one_pos,fun u => ?_⟩
    change 1*‖u‖*‖u‖ ≤ ⟪u,u⟫
    rw [one_mul,real_inner_self_eq_norm_sq,sq]
  rcases hc.fredholmAlternative_formPerturbation (compact hs.lower) (d-b) with h|h
  · obtain ⟨u,hu,he⟩ := h
    exact (hu (no_eigen hs hn (fun v => sub_eq_zero.mp (he v)))).elim
  · exact h ((innerSL ℝ F).comp (J W))

variable {u : graph W} {F : H}

lemma Forced.second (h : Forced u k F) (hf : Continuous f) (he : ⇑F =ᵐ[volume] f) :
    Weak (D W u) (rhs u k - f) := by
  apply (Tangential.LineForm.weak_iff (loc _) ((cont_rhs u k).sub hf).locallyIntegrable).mpr
  intro φ
  have ht := h (embed W φ)
  rw [real_inner_comm,real_inner_comm (J W (embed W φ)),real_inner_comm (J W (embed W φ)),
    graph_inner,J_embed,D_embed,M_embed] at ht
  have hm : ⇑(M W u) =ᵐ[volume] fun t => W t * rep u t :=
    (weight_ae u).trans (EventuallyEq.rfl.mul (rep_ae u))
  rw [inner_ae (test_ae _) (rep_ae _),inner_ae (testD_ae _) EventuallyEq.rfl,
    inner_ae (testW_ae _ _) hm,inner_ae (test_ae _) he] at ht
  let p : Line := fun t => φ.1 t * rep u t
  let q : Line := fun t => W t * φ.1 t * (W t * rep u t)
  have hp : Integrable p :=
    (φ.2.1.continuous.mul (rep_cont u)).integrable_of_hasCompactSupport φ.2.2.mul_right
  have hq : Integrable q := ((W.continuous.mul φ.2.1.continuous).mul
    (W.continuous.mul (rep_cont u))).integrable_of_hasCompactSupport φ.2.2.mul_left.mul_right
  have h₁ : Integrable (fun t => φ.1 t * f t) :=
    (φ.2.1.continuous.mul hf).integrable_of_hasCompactSupport φ.2.2.mul_right
  have h₂ : Integrable (fun t => φ.1 t * rhs u k t) :=
    (φ.2.1.continuous.mul (cont_rhs u k)).integrable_of_hasCompactSupport φ.2.2.mul_right
  have eq : (fun t => φ.1 t * rhs u k t) = fun t => p t + q t - k * p t := by
    funext t
    unfold p q rhs
    ring
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub h₂ h₁,eq,integral_sub (g := fun t => k*p t) (μ := volume)
      (show Integrable (fun t => p t + q t) from hp.add hq) (hp.const_mul k),
      integral_add hp hq,integral_const_mul]
  unfold p q
  linarith

lemma recover {g : Line} (h : Weak (D W u) g) (hc : Continuous g) :
    ContDiff ℝ 2 (rep u) ∧ deriv (deriv (rep u)) = g ∧ ⇑(D W u) =ᵐ[volume] deriv (rep u) := by
  obtain ⟨v,he,hv⟩ := classical_of_weak h hc
  have hd : Differentiable ℝ v := fun t => (hv t).differentiableAt
  have hr (t : ℝ) : HasDerivAt (rep u) (v t) t := by
    have he' : rep u = fun y => (exists_primitive u).choose + ∫ s in (0:ℝ)..y, v s := by
      funext y
      unfold rep
      rw [intervalIntegral.integral_congr_ae (g := v) (he.mono fun _ h _ => h)]
    rw [he']
    exact (intervalIntegral.integral_hasDerivAt_right (hd.continuous.intervalIntegrable _ _)
      (hd.continuous.stronglyMeasurableAtFilter _ _) hd.continuous.continuousAt).const_add _
  have hh : deriv (rep u) = v := funext fun t => (hr t).deriv
  have hh' : deriv v = g := funext fun t => (hv t).deriv
  rw [hh,hh']
  refine ⟨?_,rfl,he⟩
  change ContDiff ℝ ((0+1)+1) (rep u)
  rw [contDiff_succ_iff_deriv,hh,contDiff_succ_iff_deriv,hh',contDiff_zero]
  exact ⟨fun t => (hr t).differentiableAt,by simp,hd,by simp,hc⟩

lemma Forced.classical (hs : Shift V W d) (h : Forced u (d-b) F) (hf : Continuous f)
    (he : ⇑F =ᵐ[volume] f) :
    ShiftedSolve V f (rep u) b ∧ Represents u (lineJet (rep u)) := by
  obtain ⟨hc,hd,ha⟩ := recover (h.second hf he) ((cont_rhs _ _).sub hf)
  refine ⟨⟨hc,((Lp.memLp _).ae_eq (rep_ae u)).integrable_sq,fun t => ?_⟩,rep_ae u,ha⟩
  simp only [A,iteratedDeriv_succ,iteratedDeriv_zero,hd,Pi.sub_apply,rhs,hs.equation]
  ring

lemma solve (hs : Shift V W d) (hn : ¬ ∃ w, LineMode V (-b) w)
    (hf : Continuous f) (hi : MemLp f 2 volume) :
    ∃ u : graph W, Forced u (d-b) (hi.toLp f) ∧
      ShiftedSolve V f (rep u) b ∧ Represents u (lineJet (rep u)) := by
  obtain ⟨u,hu,_⟩ := inverse hs hn (hi.toLp f)
  exact ⟨u,hu,hu.classical hs hf hi.coeFn_toLp⟩

end Corner.Energy
