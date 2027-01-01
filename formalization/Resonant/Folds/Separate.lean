module
public import Resonant.Folds.Pair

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


def normalised (p : Y B) := (speed p.1 p.2.1 p.2.2)⁻¹ • p.2.2

lemma reg.normalised_ne (hp : reg z p) : normalised p ≠ 0 :=
  smul_ne_zero (inv_ne_zero (reg.speed_ne (a := p.1) (u := p.2.1) (v := p.2.2) hp)) hp.1.ne

lemma normalised_ker (hp : root z p) : L p.1 p.2.1 (normalised p) = 0 := by
  rw [normalised,map_smul,hp.ker,smul_zero]

lemma response (hp : reg z p) {q : Y B} (h : Jaug z p q = -dat z r) :
    q.1 = 2*p.1 * pair B (normalised p) ((gap B + z)*r) := by
  rcases p with ⟨a,u,v⟩
  rcases q with ⟨b,w,t⟩
  rw [Jaug_apply,dat,Prod.neg_mk,Prod.neg_mk,neg_neg] at h
  exact hp.rate (Prod.mk.inj (Prod.mk.inj h).2).1

lemma rates_differ (hp : reg z p) (hp' : reg z p') (hU : Patch z U)
    (he : p.1 = p'.1) (hn : p.2.1 ≠ p'.2.1) :
    ∃ r : X B, Test B U r ∧ ∃ q q' : Y B, Jaug z p q = -dat z r ∧
      Jaug z p' q' = -dat z r ∧ q.1 ≠ q'.1 := by
  by_contra! h
  have hz : ∀ r, Test B U r →
      pair B ((gap B + z) * (normalised p - normalised p')) r = 0 := by
    intro r hr
    obtain ⟨q,hq⟩ := hp.2 (-dat z r)
    obtain ⟨q',hq'⟩ := hp'.2 (-dat z r)
    have hh := h r hr q q' hq hq'
    rw [response hp hq,response hp' hq',he] at hh
    rw [pair_mul,map_sub,sub_apply,sub_eq_zero]
    exact mul_left_cancel₀ (mul_pos two_pos hp'.1.pos).ne' hh
  have hx (x : B.d.closed) (hx : ↑x ∈ U) : normalised p x = normalised p' x := by
    have ht := detect hU.sub hU.op hz x hx
    rw [ContinuousMap.mul_apply,ContinuousMap.sub_apply] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (hU.nz x hx))
  have hk := normalised_ker hp'.1
  have hg := hp'.1.eqn
  rw [← he] at hk hg
  exact hn (equal_by_kernel hp.1.pos hp.1.eqn hg (normalised_ker hp.1) hk hp.normalised_ne
    hU.op hU.sub hU.ne hx)

lemma both_transverse (hp : reg z p) (hp' : reg z p') (hU : Patch z U)
    (he : p.1 = p'.1) (hn : p.2.1 ≠ p'.2.1) (l : YY B × ℝ →L[ℝ] ℝ)
    (hl : ∀ y, l (Jboth z (p,p') y) = 0)
    (hd : ∀ t, Test B U t → l ((dat z t,dat z t),0) = 0) :
    ∀ y, l y = 0 := by
  obtain ⟨t,ht,q,q',hq,hq',hne⟩ := rates_differ hp hp' hU he hn
  have h0 := hl (q,q')
  rw [Jboth_apply,hq,hq'] at h0
  have h1 : l (0,q.1 - q'.1) = 0 := by
    have h := congrArg₂ (· + ·) h0 (hd t ht)
    rw [← map_add] at h
    simpa [show (0 : YY B) = (0,0) from rfl] using h
  have h2 (b : ℝ) : l (0,b) = 0 := by
    have h := congrArg (fun x : ℝ => (b/(q.1-q'.1)) • x) h1
    change (b/(q.1-q'.1)) • l _ = (b/(q.1-q'.1)) • (0:ℝ) at h
    rw [← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hne),
      smul_zero] at h
    exact h
  rintro ⟨⟨u,v⟩,b⟩
  obtain ⟨s,hs⟩ := hp.2 u
  obtain ⟨s',hs'⟩ := hp'.2 v
  have h := congrArg₂ (· + ·) (hl (s,s')) (h2 (b-(s.1-s'.1)))
  rw [Jboth_apply,hs,hs',← map_add,Prod.mk_add_mk,add_zero,add_sub_cancel,add_zero] at h
  exact h


end Corner.Folds

