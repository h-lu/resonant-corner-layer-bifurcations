module
public import Resonant.Folds.Transverse

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


def reg (z : X B) (p : Y B) := root z p ∧ Function.Surjective (Jaug z p)
def speed (a : ℝ) (u v : X B) := covector a u v (D u)

lemma reg.inv (h : reg z p) : (Jaug z p).IsInvertible := Jaug_invertible h.1 h.2

lemma reg.proj (h : reg z (a,u,v)) (hw : L a u w = 0) :
    w = (pair B v w) • v := by
  have hn : pair B v v = 1 := h.1.norm
  have hv : L a u v = 0 := h.1.ker
  have he : Jaug z (a,u,v) (0,0,w - (pair B v w) • v) = 0 := by
    simp [Jaug_apply,hn,hv,hw]
  rw [← map_zero (Jaug z (a,u,v))] at he
  exact sub_eq_zero.mp (congrArg (fun p : Y B => p.2.2) (h.inv.injective he))

lemma covector_norm (hp : root z (a,u,v)) : covector a u v (S B v) = a := by
  rw [covector_S (show L a u v = 0 from hp.ker),show pair B v v = 1 from hp.norm,mul_one]

lemma reg.speed_ne (h : reg z (a,u,v)) : speed a u v ≠ 0 := by
  obtain ⟨⟨b,w,r⟩,he⟩ := h.2 (0,S B v,0)
  rw [Jaug_apply] at he
  have h2 : L a u w + b • D u = S B v := (Prod.mk.inj (Prod.mk.inj he).2).1
  have h3 := congrArg (covector a u v) h2
  rw [map_add,covector_L h.1.ker,map_smul,smul_eq_mul,covector_norm h.1,zero_add] at h3
  intro hs
  rw [← speed,hs,mul_zero] at h3
  exact (show 0 < a from h.1.pos).ne h3

lemma reg.tangent (h : reg z (a,u,v)) (he : L a u w + b • D u = 0) :
    b = 0 ∧ w = (pair B v w) • v := by
  have h2 := congrArg (covector a u v) he
  rw [map_add,covector_L h.1.ker,map_smul,smul_eq_mul,← speed,zero_add,map_zero] at h2
  have hb := (mul_eq_zero.mp h2).resolve_right h.speed_ne
  exact ⟨hb,h.proj (by simpa [hb] using he)⟩

lemma reg.cube_ne (h : reg z (a,u,v)) : pair B v (v*v) ≠ 0 := by
  obtain ⟨⟨b,w,r⟩,he⟩ := h.2 (0,0,S B v)
  rw [Jaug_apply] at he
  obtain ⟨he1,he2⟩ := Prod.mk.inj (Prod.mk.inj he).2
  obtain ⟨rfl,hw⟩ := h.tangent he1
  have h3 := congrArg (covector a u v) he2
  intro hc
  rw [zero_smul,add_zero,map_add,covector_L h.1.ker,map_smul,covector_S h.1.ker,
    covector_norm h.1,hw,mul_smul_comm,map_smul,hc] at h3
  exact (show 0 < a from h.1.pos).ne (by simpa using h3)

lemma reg.rate (h : reg z (a,u,v))
    (he : L a u w + b • D u = (2:ℝ) • S B ((gap B + z) * r)) :
    b = 2 * a * pair B ((speed a u v)⁻¹ • v) ((gap B + z) * r) := by
  have h2 := congrArg (covector a u v) he
  rw [map_add,covector_L h.1.ker,map_smul,smul_eq_mul,← speed,zero_add,map_smul,
    smul_eq_mul,covector_S h.1.ker] at h2
  rw [map_smul,smul_apply,smul_eq_mul]
  field_simp [h.speed_ne]
  linarith only [h2]


end Corner.Folds

