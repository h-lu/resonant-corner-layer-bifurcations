module
public import Resonant.PacketBand.Setup

@[expose] public noncomputable section
namespace Corner.PacketBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
variable {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {P : Set X₀}
  {J : Set (E N)} {a₀ b₀ : (X₀ × ℝ) × E N → ℝ} {S : X₀ × E N → ℝ} {z₀ : X₀}

lemma Regular.estimates (ha : Regular B P a₀) (hk : IsCompact P) :
    ∃ C > 0, ∀ p ∈ P, ∀ y ∈ B.D, |a₀ ((p,0),y)| ≤ C ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc t 1,
      |a₀ ((p,u),y) - a₀ ((p,t),y)| ≤ C*(u-t) := by
  let K := (P ×ˢ Icc (0:ℝ) 1) ×ˢ B.D
  have hc : IsCompact K := (hk.prod isCompact_Icc).prod B.compact
  have hl : LocallyLipschitzOn K a₀ := by
    intro z hz
    obtain ⟨L,U,hu,he⟩ := ((ha _ hz).of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hu,he⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn a₀ K from fun z hz => (ha z hz).continuousAt.continuousWithinAt)
  refine ⟨|M|+L+1,by positivity,fun p hp y hy => ⟨?_,?_⟩⟩
  · exact (hM ((p,0),y) ⟨⟨hp,le_rfl,zero_le_one⟩,hy⟩).trans
      ((le_abs_self _).trans (by linarith [(L.coe_nonneg)]))
  intro t ht u hu
  have hh := hL.norm_sub_le (x := ((p,u),y)) ⟨⟨hp,ht.1.trans hu.1,hu.2⟩,hy⟩
    (y := ((p,t),y)) ⟨⟨hp,ht⟩,hy⟩
  simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1),
    max_eq_right (sub_nonneg.mpr hu.1),max_eq_left (sub_nonneg.mpr hu.1)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M]) (sub_nonneg.mpr hu.1))

lemma sample_bound (A : SurfaceSpec.Expansion s) (hk : IsCompact P)
    (ha : Regular B P a₀) (hs : Phase B P S) :
    ∃ C > 0, ∀ z ∈ P, ∀ h θ, ∀ I : Finset ℕ, ∀ t : ℕ → ℝ,
      (∀ i ∈ I, t i ∈ Icc (0:ℝ) 1) →
      ∑ i ∈ I, (PacketTrace.coeff A i (packet a₀ S z (t i) h θ))^2 ≤ C := by
  obtain ⟨K,hK,hb⟩ := ha.estimates hk
  have hm : 0 ≤ PacketTrace.size B ρ := Real.sqrt_nonneg _
  refine ⟨(2*(PacketTrace.size B ρ*K))^2+1,by positivity,fun z hp h θ I t ht => ?_⟩
  let f (r : ℝ) := packet a₀ S z r h θ
  have hf (r) (hr : r ∈ Icc (0:ℝ) 1) : Smooth B.D (f r) := ha.smooth hs hp hr _ _
  refine le_trans (PacketTrace.sample (c := fun i r => PacketTrace.coeff A i (f r))
    (mul_nonneg hm hK.le) ?_ ?_ ht) (by simp)
  · intro I
    refine PacketTrace.bessel_sup A (hf _ ⟨le_rfl,zero_le_one⟩) (fun y hy => ?_) _
    unfold f packet test osc
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hb _ hp y hy).1
  intro I a ha b hb'
  have h₁ := hf a ha
  have h₂ := hf b ⟨ha.1.trans hb'.1,hb'.2⟩
  have h₃ : Smooth B.D (f b-f a) := fun y hy => (h₂ y hy).sub (h₁ y hy)
  simp_rw [← PacketTrace.sub A _ (Surface.c2 h₂).cont (Surface.c2 h₁).cont]
  rw [mul_assoc]
  refine PacketTrace.bessel_sup A h₃ (fun y hy => ?_) _
  simp only [f,packet,test,Pi.sub_apply,← sub_mul,abs_mul,osc]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    ((hb _ hp _ hy).2 a ha b hb')

end Corner.PacketBand
