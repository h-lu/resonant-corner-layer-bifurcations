module
public import Proofs.Spectrum.Order

/-! Classical real modes numbered from one. Choosing a common sign makes
the first eigenfunction positive without changing the orthogonal expansion. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

lemma sign_constant {f : Line} (hf : Continuous f) {S : Set ℝ} (hc : S.OrdConnected)
    (hn : ∀ s ∈ S, f s ≠ 0) {x : ℝ} (hx : x ∈ S) (h : 0 < f x) :
    ∀ t ∈ S, 0 < f t := by
  intro t ht
  by_contra! hh
  obtain ⟨s,hs,he⟩ := hc.isPreconnected.intermediate_value ht hx hf.continuousOn
    (show (0:ℝ) ∈ Icc (f t) (f x) from ⟨hh,h.le⟩)
  exact hn s hs he

structure ModeList (V : Line) (l : ℕ → ℝ) (e : ℕ → Line) : Prop where
  inc : StrictMonoOn l (Ici 1)
  lim : Tendsto l atTop atTop
  pos : ∀ t, 0 < e 1 t
  mode : ∀ n : ℕ, 1 ≤ n → LineMode V (l n) (e n) ∧ (∫ t, e n t ^ 2) = 1
  total : ∀ f : Line, MemLp f 2 → (∀ i : ℕ, 1 ≤ i → (∫ t, f t * e i t) = 0) →
    f =ᵐ[volume] 0

lemma LineForm.basis_total {ι : Type*} (b : HilbertBasis ι ℝ LineForm.H)
    {f : Line} (h : MemLp f 2) (hh : ∀ i, ⟪h.toLp f,b i⟫ = 0) : f =ᵐ[volume] 0 := by
  have he := b.tsum_inner_mul_inner (h.toLp f) (h.toLp f)
  simp only [hh,zero_mul,tsum_zero,real_inner_self_eq_norm_sq] at he
  have hz : h.toLp f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  have hm := h.coeFn_toLp.symm
  rw [hz] at hm
  exact hm.trans (Lp.coeFn_zero _ _ _)

open LineForm in
theorem Confines.mode_list {V : Line} (hV : Confines V) : ∃ l e, ModeList V l e := by
  obtain ⟨A,d,hA,hd⟩ := weight_exists hV
  obtain ⟨s,b,κ,u,hj,he,hf⟩ := basis hA
  have := infinite_index b
  obtain ⟨p,hp,ht⟩ := enumeration κ (LineForm.injective b hj he hV hd) hf
  have hn (i : s) : ‖J A (u i)‖ = 1 := by rw [hj]; exact b.orthonormal.1 _
  have hl : ∀ i, κ (p 0) ≤ κ i := by
    intro i
    obtain ⟨n,rfl⟩ := p.surjective i
    exact hp.monotone (Nat.zero_le _)
  let l := fun n : ℕ => κ (p (n-1)) - d
  let f := fun n : ℕ => rep (u (p (n-1)))
  let e := fun n : ℕ => if 0 < f 1 0 then f n else -f n
  have hm (n : ℕ) : LineMode V (l n) (f n) ∧ (∫ t, f n t ^ 2) = 1 :=
    (he _).mode (hn _) hd
  have hz : ∀ t, f 1 t ≠ 0 := (he (p 0)).at_min_nonzero (hn _) (rayleigh b hj he hl) hV hd
  refine ⟨l,e,?_,?_,?_,?_,?_⟩
  · intro i hi j _ hij
    change 1 ≤ i at hi
    exact sub_lt_sub_right (hp (show i-1 < j-1 by omega)) _
  · simpa [l,sub_eq_add_neg,Function.comp_def] using
      tendsto_atTop_add_const_right atTop (-d) (ht.comp (tendsto_sub_atTop_nat 1))
  · have hn' : ∀ t, e 1 t ≠ 0 := by intro t; unfold e; split <;> simp [hz]
    have h0 : 0 < e 1 0 := by
      unfold e; split
      · assumption
      · rw [Pi.neg_apply]; linarith [(hz 0).lt_or_gt.resolve_right (by assumption)]
    have hc : Continuous (e 1) := by
      unfold e; split
      · exact (hm _).1.1.continuous
      · exact (hm _).1.1.continuous.neg
    exact fun t => sign_constant hc ordConnected_univ (fun x _ => hn' x) (mem_univ _) h0 _ trivial
  · intro n _
    unfold e; split
    · exact hm n
    · exact ⟨(hm n).1.neg,by simpa using (hm n).2⟩
  · intro w hw horth
    apply basis_total b hw
    intro i
    obtain ⟨n,rfl⟩ := p.surjective i
    have hbi : ⇑(b (p n)) =ᵐ[volume] f (n+1) := by
      rw [← hj]
      simpa [f] using rep_ae (u (p n))
    rw [inner_ae hw.coeFn_toLp hbi]
    specialize horth (n+1) (by omega)
    unfold e at horth
    split at horth
    · exact horth
    · simpa [integral_neg] using horth

namespace ModeList
variable {V : Line} {l : ℕ → ℝ} {e : ℕ → Line} (hm : ModeList V l e)
include hm

lemma exhaustive (hV : Confines V) (a : ℝ) (v : Line) (h : LineMode V a v) :
    ∃ i : ℕ, 1 ≤ i ∧ a = l i ∧ ∃ c : ℝ, v = c • e i := by
  by_cases he : ∃ i, 1 ≤ i ∧ a = l i
  · obtain ⟨i,hi,rfl⟩ := he
    exact ⟨i,hi,rfl,h.simple hV (hm.mode i hi).1⟩
  push Not at he
  have hv := hm.total v h.2.1 (fun i hi => h.orthogonal (hm.mode i hi).1 hV (he i hi))
  have hh : (∫ t, v t ^ 2) = 0 := by
    apply (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hv] with t ht
    simp [ht]
  exact False.elim (h.2.2.1.ne' hh)

lemma spectrum (hV : Confines V) (h2 : 0 < l 2) : LineSpectrum V (l 1) (e 1) :=
  ⟨l,e,hm.inc,hm.lim,rfl,h2,rfl,hm.pos,hm.mode,hm.exhaustive hV,hm.total⟩

end ModeList
end Tangential

