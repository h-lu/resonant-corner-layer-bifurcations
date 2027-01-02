module
public import Resonant.LineForm

/-! The ordered, complete, real list on the undilated line. -/
public noncomputable section
namespace Corner.Energy
open MeasureTheory Set Filter Topology Tangential.LineForm
open scoped RealInnerProductSpace
set_option autoImplicit false
variable {V w : Line} {W : Weight} {d l : ℝ}

lemma minus_mode (h : WeakLineMode V l (lineJet w)) :
    WeakLineMode V l (lineJet (-w)) := by
  obtain ⟨⟨hu,hv,hi,ht⟩,hn,he⟩ := h
  simp only [lineJet] at *
  refine ⟨⟨hu.neg,?_,?_,?_⟩,?_,?_⟩
  · change MemLp (deriv (-w)) 2 volume
    rw [deriv.neg']
    exact hv.neg
  · simpa only [Pi.neg_apply,neg_sq] using hi
  · intro f hf hc
    simpa only [Pi.neg_apply,deriv.neg,neg_mul,← neg_add,integral_neg,neg_zero]
      using congrArg Neg.neg (ht f hf hc)
  · simpa only [Pi.neg_apply,neg_sq] using hn
  · intro f hf
    have hm := he f hf
    simp only [lineForm,deriv.neg,Pi.neg_apply,mul_neg,← neg_add,integral_neg] at hm ⊢
    exact congrArg Neg.neg hm

lemma finite_sum_ae {ι : Type*} (u : ι → H) (f : ι → Line) (a : ι → ℝ)
    (hu : ∀ i, ⇑(u i) =ᵐ[volume] f i) (s : Finset ι) :
    ⇑(∑ i ∈ s, a i • u i) =ᵐ[volume] fun x => ∑ i ∈ s, a i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [Lp.coeFn_smul (a i) (u i),hu i,ih] with x h₁ h₂ h₃
    rw [Pi.add_apply,h₁,Pi.smul_apply,smul_eq_mul,h₂,h₃]

lemma approx {ι : Type*} (b : HilbertBasis ι ℝ H) (p : ℕ ≃ ι) (e : ℕ → Line)
    (hb : ∀ i, ⇑(b (p i)) =ᵐ[volume] e i) (f : Line) (hf : MemLp f 2 volume)
    (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → ℝ, (∫ s, (f s - ∑ i, a i * e i.val s)^2) < ε^2 := by
  let F := hf.toLp _
  let c : ℕ → ℝ := fun i => b.repr F (p i)
  have hh : HasSum (fun i => c i • b (p i)) F := p.hasSum_iff.mpr (b.hasSum_repr F)
  obtain ⟨n,hn⟩ := (hh.tendsto_sum_nat.eventually (Metric.ball_mem_nhds F he)).exists
  refine ⟨n,fun i => c i.val,?_⟩
  let g := ∑ i ∈ Finset.range n, c i • b (p i)
  have hu : ‖F - g‖ < ε := by
    rw [← dist_eq_norm,dist_comm]
    exact hn
  have hG : ⇑(F-g) =ᵐ[volume] fun s => f s - ∑ i : Fin n, c i.val * e i.val s := by
    refine (Lp.coeFn_sub F g).trans ?_
    filter_upwards [hf.coeFn_toLp,finite_sum_ae (fun i => b (p i)) e c hb (Finset.range n)]
      with x hx hy
    change F x - g x = _
    exact congrArg₂ (fun r t => r-t) hx (hy.trans (Fin.sum_univ_eq_sum_range
      (fun i => c i * e i x) n).symm)
  have ht := pow_lt_pow_left₀ hu (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rwa [norm_sq,integral_congr_ae (hG.mono (fun _ h => congrArg (fun t => t^2) h))] at ht

lemma classical_weak (hV : Matched V) (hs : Shift V W d)
    {ι : Type*} (b : HilbertBasis ι ℝ H) {κ : ι → ℝ} {u : ι → graph W}
    (hj : ∀ i, J W (u i) = b i) (he : ∀ i, Eigen (u i) (κ i))
    (hw : LineMode V l w) : WeakLineMode V l (lineJet w) := by
  have hn (i) : ‖J W (u i)‖ = 1 := by rw [hj]; exact b.orthonormal.1 _
  have hm (i) : LineMode V (κ i - d) (rep (u i)) :=
    mode_of_transfer ((he i).mode (hn i) hs.equation).1 ((he i).mode (hn i) hs.equation).2
  have hsome : ∃ i, l = κ i - d := by
    by_contra! hnone
    have hzero : w =ᵐ[volume] 0 := by
      apply basis_total b hw.mem
      intro i
      rw [← hj,inner_ae (MemLp.coeFn_toLp _) (rep_ae _)]
      exact hw.transfer.orthogonal (hm i).transfer hV.confines (hnone i)
    exact hw.transfer.ne ((hw.1.continuous.ae_eq_iff_eq volume continuous_zero).mp hzero)
  obtain ⟨i,rfl⟩ := hsome
  have hu := of_eigen hs (hn i) (he i)
  rcases hw.eq_or_neg_of_smul (hm i) (hw.transfer.simple hV.confines (hm i).transfer)
    with rfl|rfl
  · exact hu
  · exact minus_mode hu

theorem undilated (hV : Matched V) : LineSpectrum V := by
  obtain ⟨W,d,hs⟩ := shift hV
  obtain ⟨s,b,κ,u,hj,he,hfin⟩ := basis hs.lower
  let : Infinite s := infinite_index b
  obtain ⟨p,hp,ht⟩ := enumeration κ
    (Tangential.LineForm.injective b hj he hV.confines hs.equation) hfin
  have hn (i) : ‖J W (u i)‖ = 1 := by rw [hj]; exact b.orthonormal.1 _
  have hb (i) : ⇑(b (p i)) =ᵐ[volume] rep (u (p i)) := by rw [← hj]; exact rep_ae _
  refine ⟨fun _ _ => classical_weak hV hs b hj he, fun _ _ => weak_classical hs,
    fun n => κ (p n) - d,fun n => rep (u (p n)),?_,?_,?_,?_,approx b p _ hb⟩
  · exact fun _ _ hij => sub_le_sub (hp.monotone hij) le_rfl
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-d) ht
  · intro n
    have h := (he (p n)).mode (hn _) hs.equation
    exact mode_of_transfer h.1 h.2
  · intro i j hij
    rw [← inner_ae (hb i) (hb j)]
    exact b.orthonormal.2 (p.injective.ne hij)

end Corner.Energy
