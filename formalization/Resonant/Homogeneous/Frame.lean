module
public import Resonant.Homogeneous.Dense

@[expose] public noncomputable section
namespace Corner.Homogeneous
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}
open Angular Module
variable {i₀ : Fin N} {σ : Fin N →₀ ℕ}

@[instance_reducible] def innerCore (hN : 3 ≤ N) (l : ℕ) : InnerProductSpace.Core ℝ (harmonics N l) where
  inner p q := br p.val q.val
  conj_inner_symm p q := by simpa using br_comm q.val p.val
  re_inner_nonneg _ := br_nonneg _
  add_left p q u := br_add (by omega) (mem_harmonics.mp p.property).reg.continuous
    (mem_harmonics.mp q.property).reg.continuous (mem_harmonics.mp u.property).reg.continuous
  smul_left p q a := by simpa using br_smul p.val q.val a
  definite p hp := Subtype.ext (br_eq_zero hN p.property hp)

structure Frame (N l : ℕ) where
  vec : Fin (dim N l) → Field N
  solid : ∀ i, Solid l (vec i)
  orth : ∀ i j, br (vec i) (vec j) = if i = j then 1 else 0
  expand : ∀ p, Solid l p → ∑ i, br (vec i) p • vec i = p

def frame (hN : 3 ≤ N) (l : ℕ) : Frame N l := by
  letI hcore := innerCore hN l
  letI : NormedAddCommGroup (harmonics N l) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (harmonics N l) := InnerProductSpace.ofCore hcore.toCore
  let B := stdOrthonormalBasis ℝ (harmonics N l)
  refine ⟨fun i => (B i).val,fun i => (B i).property,
    fun i j => orthonormal_iff_ite.mp B.orthonormal i j,?_⟩
  intro p hp
  have h := B.sum_repr ⟨p,hp⟩
  simp only [OrthonormalBasis.repr_apply_apply] at h
  have h' := congrArg (harmonics N l).subtype h
  rw [map_sum] at h'
  simp only [map_smul] at h'
  exact h'



lemma br_sum {ι : Type*} (s : Finset ι) (u : ι → Field N) (hN : 2 ≤ N)
    (hu : ∀ i, Continuous (u i)) (hf : ContinuousOn f (sphere N)) :
    br (∑ i ∈ s, u i) f = ∑ i ∈ s, br (u i) f := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq compact.isClosed
    (⟨_,hf.domRestrict⟩ : C(↥(sphere N),ℝ))
  have he : EqOn g f (sphere N) := fun x hx => DFunLike.congr_fun hg ⟨x,hx⟩
  have ht (p : Field N) : br p f = br p g := by
    rw [br_comm,← br_congr _ _ _ he,br_comm]
  simp_rw [ht,br,avg,Finset.sum_mul,Finset.sum_apply]
  exact integral_finsetSum _ fun i _ => integrable hN ((hu i).mul g.continuous)

lemma Frame.test (B : Frame N l) (hN : 3 ≤ N) (hf : ContinuousOn f (sphere N))
    (hp : Solid l p) : br p f = ∑ i, br (B.vec i) p * br (B.vec i) f := by
  conv_lhs => lhs; rw [← B.expand p hp]
  rw [br_sum Finset.univ (fun i => br (B.vec i) p • B.vec i) (by omega) (fun i => continuous_const.smul (B.solid i).reg.continuous) hf]
  exact Finset.sum_congr rfl fun _ _ => br_smul _ _ _

theorem frame_complete (hN : 3 ≤ N) (B : ∀ l, Frame N l) (hf : ContinuousOn f (sphere N))
    (ho : ∀ l i, br ((B l).vec i) f = 0) : ∀ x ∈ sphere N, f x = 0 := by
  apply complete hN hf
  intro l p hp
  rw [(B l).test hN hf hp]
  simp [ho]


end Corner.Homogeneous
