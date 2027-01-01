module
public import Resonant.Smooth.Maximum

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma boundary_max (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hc : ∀ y ∈ d.closed, ContDiffAt ℝ 1 f y)
    (hi : ∀ y ∈ d.Ω, ContDiffAt ℝ 2 f y)
    (hn : Neumann d f) (he : ∀ y ∈ d.Ω, Lap f y = f y)
    (hm : IsMaxOn f d.closed x) : f x ≤ 0 := by
  by_contra! h
  obtain ⟨b,hb,hz,hs,hg,hN⟩ := barrier hd hx
  obtain ⟨C,hC⟩ := hd.compact.exists_bound_of_continuousOn
    ((lap_cont (d := d) (fun _ _ => hb.contDiffAt)).sub hb.continuous.continuousOn)
  have h0 := frontier_subset_closure hx
  have hp : 0 < C+1 := by linarith [(norm_nonneg _).trans (hC x h0)]
  let t := f x / (C+1)
  have ht : 0 < t := div_pos h hp
  let A := f - t • b
  have ha (y) (hy : y ∈ d.closed) : ContDiffAt ℝ 1 A y :=
    (hc y hy).sub (contDiffAt_const.smul (hb.contDiffAt.of_le (by decide)))
  have hd' : fderiv ℝ A x (gradient b x) < 0 := by
    have h₁ := (hc x h0).differentiableAt (by decide)
    have h₂ := hb.differentiable (by decide) x
    rw [show A = f - t • b from rfl,fderiv_sub h₁ (h₂.const_smul t),sub_apply,hN f hn,
      fderiv_const_smul h₂,smul_apply,smul_eq_mul]
    exact sub_neg.mpr (mul_pos ht (grad_dir_pos hg))
  obtain ⟨y,hy,hxy⟩ := inward_improves (hb.differentiable (by decide) x) hs (hz x hx) hg
    ((ha x h0).differentiableAt (by decide)) hd'
  obtain ⟨w,hw,hw'⟩ := hd.compact.exists_isMaxOn ⟨y,subset_closure hy⟩
    (show ContinuousOn A d.closed from fun z hh => (ha z hh).continuousAt.continuousWithinAt)
  have hh : f x < A w := by
    have he : A x = f x := by simp [A,hz x hx]
    rw [← he]
    exact hxy.trans_le (hw' (subset_closure hy))
  have hwO : w ∈ d.Ω := by
    by_contra hwO
    have h' : w ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hw,hwO⟩
    have h'' : A w = f w := by simp [A,hz w h']
    exact hh.not_ge (h''.trans_le (hm hw))
  have hmax : IsLocalMax A w := by
    filter_upwards [hd.isOpen.mem_nhds hwO] with z hz
    exact hw' (subset_closure hz)
  have hc2 : ContDiffAt ℝ 2 A w :=
    (hi w hwO).sub (contDiffAt_const.smul hb.contDiffAt)
  have hl := lap_nonpos hc2 hmax
  have hl' : Lap A w = A w - t * (Lap b w - b w) := by
    unfold A
    rw [Lap,(hi w hwO).laplacian_sub (show ContDiffAt ℝ 2 (t • b) w from
      contDiffAt_const.smul hb.contDiffAt),InnerProductSpace.laplacian_smul t hb.contDiffAt]
    change Lap f w - t * Lap b w = _
    rw [he w hwO]
    simp only [Lap,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hle : Lap b w - b w ≤ C := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using hC w hw)
  have hlt : t * (Lap b w - b w) < f x :=
    (mul_lt_mul_of_pos_left (show Lap b w - b w < C+1 by linarith) ht).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  linarith

lemma nonpos (hd : Geometry d) (hc : ∀ y ∈ d.closed, ContDiffAt ℝ 1 f y)
    (hi : ∀ y ∈ d.Ω, ContDiffAt ℝ 2 f y)
    (hn : Neumann d f) (he : ∀ y ∈ d.Ω, Lap f y = f y) (hx : x ∈ d.closed) : f x ≤ 0 := by
  obtain ⟨w,hw,hm⟩ := hd.compact.exists_isMaxOn ⟨x,hx⟩
    (show ContinuousOn f d.closed from fun z hh => (hc z hh).continuousAt.continuousWithinAt)
  refine (hm hx).trans ?_
  by_cases hy : w ∈ d.Ω
  · rw [← he _ hy]
    apply lap_nonpos (hi _ hy)
    filter_upwards [hd.isOpen.mem_nhds hy] with y h
    exact hm (subset_closure h)
  exact boundary_max hd (hd.isOpen.frontier_eq.symm ▸ ⟨hw,hy⟩) hc hi hn he hm

structure Nice (d : Data N) (f : Field N) : Prop where
  reg : ∀ y ∈ d.closed, ContDiffAt ℝ 1 f y
  inside : ∀ y ∈ d.Ω, ContDiffAt ℝ 2 f y
  bdy : Neumann d f

lemma Nice.le (hd : Geometry d) (hf : Nice d f) (hg : Nice d g)
    (he : ∀ y ∈ d.Ω, f y - Lap f y = g y - Lap g y) (hx : x ∈ d.closed) :
    f x ≤ g x := by
  refine sub_nonpos.mp (nonpos hd (f := f-g)
    (fun y h => (hf.reg y h).sub (hg.reg y h))
    (fun y h => (hf.inside y h).sub (hg.inside y h)) ?_ ?_ hx)
  · intro y hy w hw
    have hh := frontier_subset_closure hy
    rw [fderiv_sub ((hf.reg y hh).differentiableAt (by decide))
      ((hg.reg y hh).differentiableAt (by decide)),sub_apply,hf.bdy y hy w hw,hg.bdy y hy w hw,
      sub_zero]
  · intro y hy
    rw [Lap,(hf.inside _ hy).laplacian_sub (hg.inside _ hy)]
    change Lap f y - Lap g y = f y - g y
    linarith [he y hy]

lemma Nice.unique (hd : Geometry d) (hf : Nice d f) (hg : Nice d g)
    (he : ∀ y ∈ d.Ω, f y - Lap f y = g y - Lap g y) : Same d f g :=
  fun _ hx => le_antisymm (hf.le hd hg he hx) (hg.le hd hf (fun _ hy => (he _ hy).symm) hx)

end Corner.Up

