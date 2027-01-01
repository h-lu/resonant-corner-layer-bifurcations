module
public import Resonant.Reduce.Graph

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



structure Resolution (B : Base N) (h : ℝ) (f : Field N) where
  pos : 0 < h
  reg : ClassicalField B.d f
  setup : Setup B.d (fun _ => f) h 1 1
  spec : Physical.Expansion setup
  fields : ℕ → Field N
  modes : ∀ i, WMode B.d (fun _ => f) 1 1 h (spec.val i) (fields i)
  rep : ∀ i, Represents (spec.vec i) (fieldJet (fields i))

lemma resolution (B : Base N) (hh : 0 < h) (hf : ClassicalField B.d f) :
    Nonempty (Resolution B h f) := by
  obtain ⟨A⟩ := expansion (plain_setup B hh hf)
  obtain ⟨e,he,hv⟩ := A.realize
  exact ⟨hh,hf,_,A,e,he,hv⟩

namespace Resolution
variable (A : Resolution B h f)

def base : X B := res B (classical_cont A.reg)
def val := A.spec.val
lemma mode (i : ℕ) : Mode B.d h f (A.val i) (A.fields i) :=
  (mode_iff (U := fun _ => f)).mpr (A.modes i)
def vec (i : ℕ) := res B (classical_cont (A.mode i).1)

lemma field_eq (i) (x : B.d.closed) : A.fields i x = A.vec i x := rfl
lemma base_eq (x : B.d.closed) : f x = A.base x := rfl
lemma count {S : Set ℝ} (hS : BddAbove S) :
    Count B.d h f S (A.val ⁻¹' S).ncard :=
  (count_iff (U := fun _ => f) _ _).mpr (A.spec.count hS A.modes (A.spec.ortho_fields A.rep))

lemma finite {S : Set ℝ} (hS : BddAbove S) : (A.val ⁻¹' S).Finite := A.spec.finite hS

lemma acts (i) : Acts h A.base (A.vec i) (A.val i • A.vec i) :=
  Acts.of_classical A.pos (A.mode i).1 A.base_eq (A.field_eq i)
    (fun _ hx => (A.mode i).2.2 _ hx)

lemma ortho (i j) : pair B (A.vec i) (A.vec j) = if i = j then 1 else 0 := by
  rw [pair_rep (A.field_eq i) (A.field_eq j)]
  split
  · subst j; exact (A.mode i).2.1
  · rename_i h
    simpa [weighted,Pairing] using A.spec.ortho_fields A.rep i j h

lemma image (i) : emb B (A.vec i) = A.spec.basis i := by
  rw [← A.spec.image]
  apply Lp.ext
  have h1 : ⇑(J B.ok (A.spec.vec i)) =ᵐ[volume.restrict B.d.Ω] A.fields i :=
    Nonlinear.val (A.rep i)
  have h2 := A.setup.M_ae h1
  refine (into_res B (classical_cont (A.mode i).1)).trans ?_
  simp only [Pi.one_apply,Real.sqrt_one,div_one,one_mul] at h2
  exact h2.symm

def coeff (i : ℕ) : X B →L[ℝ] ℝ := pair B (A.vec i)

lemma parseval (u v : X B) :
    HasSum (fun i => A.coeff i u * A.coeff i v) (pair B u v) := by
  have he (i) : ⟪emb B u,A.spec.basis i⟫ * ⟪A.spec.basis i,emb B v⟫ =
      A.coeff i u * A.coeff i v := by
    rw [real_inner_comm,← A.image]; rfl
  simpa only [he,pair_inner] using A.spec.basis.hasSum_inner_mul_inner (emb B u) (emb B v)

lemma sum_sq (u : X B) : HasSum (fun i => (A.coeff i u)^2) (‖emb B u‖^2) := by
  simpa only [sq,pair_self] using A.parseval u u

lemma total (hu : ∀ i, A.coeff i u = 0) : u = 0 := by
  by_contra h
  have hs := (A.parseval u u).unique (by simp [hu] : HasSum (fun i => A.coeff i u * A.coeff i u) 0)
  exact (pair_pos h).ne' hs

lemma diagonal (hv : Acts h A.base v p) (i) :
    A.coeff i p = A.val i * A.coeff i v := by
  rw [coeff,← (A.acts i).symm hv A.pos,map_smul,smul_apply,smul_eq_mul]

end Resolution


end Corner.Reduce

