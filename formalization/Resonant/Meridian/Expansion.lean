module
public import Resonant.Meridian.Count

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


lemma Rep.sum {ι : Type*} (K : Finset ι) {Y : ι → H} {F : ι → Wave} (h : ∀ i ∈ K, Rep (Y i) (F i)) :
    Rep (∑ i ∈ K, Y i) (∑ i ∈ K, F i) := by
  induction K using Finset.induction_on with
  | empty => simpa using Rep.zero
  | @insert i K hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

abbrev unit : ℂ := Real.sqrt period

lemma unit_ne : unit ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr positive).ne'

lemma finite_expansion {e : ℕ → Wave} (b : HilbertBasis ℕ ℂ H)
    (hr : ∀ i, Rep (unit • b i) (e i)) (hf : WaveL2 f) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → ℂ, waveNorm (f - ∑ i, a i • e i.val) < ε := by
  let y := rep f
  let a (i : ℕ) := b.repr y i
  have hp := Real.sqrt_pos.mpr positive
  obtain ⟨n,hn⟩ := ((b.hasSum_repr y).tendsto_sum_nat.eventually
    (Metric.ball_mem_nhds y (mul_pos hε hp))).exists
  refine ⟨n,fun i => a i.val / unit,?_⟩
  have hrep : Rep (∑ i ∈ Finset.range n, a i • b i)
      (∑ i : Fin n, (a i.val / unit) • e i.val) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Rep.sum
    intro i _
    have h := (hr i.val).smul (a i.val / unit)
    rwa [smul_smul,div_mul_cancel₀ _ unit_ne] at h
  rw [((read hf).sub hrep).normalized,div_lt_iff₀ hp,← dist_eq_norm,dist_comm]
  exact hn

lemma orth_fields {e : ℕ → Wave} (b : HilbertBasis ℕ ℂ H) (hr : ∀ i, Rep (unit • b i) (e i))
    (i j : ℕ) (hij : i ≠ j) : bracket (e i) (e j) = 0 := by
  rw [(hr i).bracket_eq (hr j),inner_smul_left,inner_smul_right,b.orthonormal.2 hij,
    mul_zero,mul_zero,zero_div]

namespace Realization

variable (D : Realization v M h m) (R : Resolution D.prob)

lemma entry (hr : Regular D.prob) (i : ℕ) :
    ∃ e, CMode v M h m (R.val i) e ∧ Rep (unit • R.basis i) e := by
  have hn : ‖J D.scale.A (unit • R.vec i)‖ = Real.sqrt period := by
    rw [map_smul,R.image,norm_smul,R.basis.orthonormal.1 i,mul_one,unit,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  obtain ⟨f,hf,hrep⟩ := D.smooth_eigen hr ((R.eig i).scale unit) hn
  refine ⟨f,hf,?_⟩
  rw [← R.image,← map_smul]
  exact hrep.val

theorem spectrum (hr : Regular D.prob) : MeridianSpectrum v M h m := by
  obtain ⟨E⟩ := resolve D.prob
  choose e he hu using D.entry E hr
  have ho := orth_fields E.basis hu
  refine ⟨⟨E.val,e,E.mono,E.high,fun i => ⟨he i,D.ordered E he ho i⟩,ho,
    fun _ hf _ hε => finite_expansion E.basis hu hf hε⟩,fun _ _ => D.forward,
    fun _ _ => D.backward hr,fun hzero _ => D.inverse hr hzero⟩

end Realization


end Corner.Meridian
