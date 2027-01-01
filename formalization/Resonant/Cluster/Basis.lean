module
public import Resonant.Cluster.Scalar
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}

/-- An actual weighted resolution at one parameter, with normalization
in the measure b⁻² dx. A positive scalar multiplier is restored separately. -/
structure Spectrum (β : Weight B) (U : Family N) (h : ℝ) where
  setup : Setup B.d U h β.field 1
  reg : ClassicalField B.d (U h)
  data : Physical.Expansion setup
  field : ℕ → Field N
  mode : ∀ i, WMode B.d U β.field 1 h (data.val i) (field i)
  rep : ∀ i, Represents (data.vec i) (fieldJet (field i))

lemma spectrum (β : Weight B) (hh : 0 < h) (hu : ClassicalField B.d (U h)) :
    Nonempty (Spectrum β U h) := by
  let D : Setup B.d U h β.field 1 := ⟨B.ok,hh,hu.1,β.smooth,β.pos,one_pos⟩
  obtain ⟨A⟩ := expansion D
  obtain ⟨e,he,hv⟩ := A.realize
  exact ⟨D,hu,A,e,he,hv⟩

namespace Spectrum
variable (A : Spectrum β U h)

def base : X B := res B (classical_cont A.reg)
def val := A.data.val
def vec (i : ℕ) := res B (classical_cont (A.mode i).1)
def coeff (i : ℕ) := β.mass (A.vec i)

lemma field_eq (i : ℕ) : Realizes B (A.field i) (A.vec i) := fun _ => rfl
lemma base_eq : Realizes B (U h) A.base := fun _ => rfl

lemma count (hi : BddAbove I) (hc : 0 < c h) :
    WCount B.d U β.field c h I (A.val ⁻¹' I).ncard :=
  (count_scale hc).mpr (A.data.count hi A.mode (A.data.ortho_fields A.rep))

lemma finite (hi : BddAbove I) : (A.val ⁻¹' I).Finite := A.data.finite hi

lemma acts (i : ℕ) :
    Acts h A.base (A.vec i) (A.val i • (β.density * A.vec i)) := by
  refine Acts.of_classical A.setup.pos (A.mode i).1 A.base_eq (A.field_eq i) ?_
  intro x hx
  have he := (A.mode i).2.2 x hx
  rw [Tphys] at he
  rw [ContinuousMap.smul_apply,ContinuousMap.mul_apply,Weight.den,smul_eq_mul,← A.field_eq]
  have hp := β.pos x x.2
  unfold val
  field_simp
  exact (mul_comm ..).trans he

lemma ortho (i j : ℕ) : A.coeff i (A.vec j) = if i = j then 1 else 0 := by
  rw [coeff,β.represented (h := h) (A.field_eq i) (A.field_eq j)]
  split
  · subst j; exact (A.mode i).2.1
  · exact A.data.ortho_fields A.rep i j (by assumption)

lemma image (i : ℕ) : emb B (β.inv * A.vec i) = A.data.basis i := by
  rw [← A.data.image]
  apply Lp.ext
  have h₁ : ⇑(Physical.J B.ok (A.data.vec i)) =ᵐ[volume.restrict B.d.Ω] A.field i :=
    Nonlinear.val (A.rep i)
  have h₂ := A.setup.M_ae h₁
  filter_upwards [emb_eq (β.inv * A.vec i),h₂,
    ae_restrict_mem B.ok.isOpen.measurableSet] with x hx hy hm
  refine hx.trans (Eq.trans ?_ hy.symm)
  rw [extn_eq _ (subset_closure hm),ContinuousMap.mul_apply,Weight.inv_apply,
    ← A.field_eq,Pi.one_apply,Real.sqrt_one,one_div]

lemma parseval (u v : X B) :
    HasSum (fun i => A.coeff i u * A.coeff i v) (β.mass u v) := by
  have he (i : ℕ) : ⟪emb B (β.inv*u),A.data.basis i⟫ * ⟪A.data.basis i,emb B (β.inv*v)⟫ =
      A.coeff i u * A.coeff i v := by
    rw [real_inner_comm,← A.image]; rfl
  simpa only [he,Weight.mass_pair,pair_inner] using
    A.data.basis.hasSum_inner_mul_inner (emb B (β.inv*u)) (emb B (β.inv*v))

lemma sum_sq (u : X B) : HasSum (fun i => (A.coeff i u)^2) (‖emb B (β.inv*u)‖^2) := by
  simpa only [sq,Weight.mass_self] using A.parseval u u

lemma total (hu : ∀ i, A.coeff i u = 0) : u = 0 := by
  by_contra h
  have hs := (A.parseval u u).unique (by simp [hu] :
    HasSum (fun i => A.coeff i u * A.coeff i u) 0)
  exact (β.mass_pos h).ne' hs

lemma diagonal (hv : Acts h A.base v p) (i : ℕ) :
    pair B (A.vec i) p = A.val i * A.coeff i v := by
  rw [← (A.acts i).symm hv A.setup.pos,map_smul,smul_apply,smul_eq_mul,coeff,Weight.mass_left]

end Spectrum


end Corner.Cluster
