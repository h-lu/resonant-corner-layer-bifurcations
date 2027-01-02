module
public import Resonant.Smooth.Combine
public import Resonant.Folds.PhysicalArc
public import Resonant.Isolate.Simple
public import Resonant.Reduce.Real

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Isolate
variable {N : ℕ} {B : Base N} {φ : Field N} {h : ℝ} {u w v z : X B}

lemma regular_root (hp : Folds.root z (a,u,v))
    (hproj : ∀ w : X B, L a u w = 0 → w = pair B v w • v)
    (hc : pair B v (v*v) ≠ 0) (hd : speed a u v ≠ 0) : reg z (a,u,v) := by
  obtain ⟨hf,hi⟩ := Jaug_fredholm z hp.pos
  suffices hx : ∀ p, Jaug z (a,u,v) p = 0 → p = 0 by
    exact ⟨hp,(injective_inv hf hi hx).surjective⟩
  rintro ⟨b,w,r⟩ he
  rw [Jaug_apply] at he
  have hr : 2*pair B v r = 0 := (Prod.mk.inj he).1
  obtain ⟨hL,hR⟩ := Prod.mk.inj (Prod.mk.inj he).2
  change L a u w + b • D u = 0 at hL
  change L a u r + (2:ℝ) • S B (v*w) + b • D v = 0 at hR
  have hv : L a u v = 0 := hp.ker
  have hs := congrArg (covector a u v) hL
  rw [map_add,covector_L hv,map_smul,smul_eq_mul,← speed,zero_add,map_zero] at hs
  obtain rfl := (mul_eq_zero.mp hs).resolve_right hd
  rw [zero_smul,add_zero] at hL hR
  have hw := hproj _ hL
  have hq := congrArg (covector a u v) hR
  rw [map_add,covector_L hv,map_smul,smul_eq_mul,covector_S hv,zero_add,map_zero,
    hw,mul_smul_comm,map_smul,smul_eq_mul] at hq
  have ha : 0 < a := hp.pos
  have h₀ : pair B v w = 0 := by
    by_contra hn
    exact mul_ne_zero two_ne_zero (mul_ne_zero ha.ne' (mul_ne_zero hn hc)) hq
  rw [h₀,zero_smul] at hw
  subst w
  rw [mul_zero,map_zero,smul_zero,add_zero] at hR
  have he' := hproj _ hR
  rw [(mul_eq_zero.mp hr).resolve_left two_ne_zero,zero_smul] at he'
  subst r
  rfl

lemma project_of_simple (hh : 0 < h) (hf : ClassicalField B.d φ) (hu : Realizes B φ u)
    (hc : Count B.d h φ {0} 1) (hv : L (h^3) u v = 0) (hn : pair B v v = 1)
    (w : X B) (hw : L (h^3) u w = 0) : w = pair B v w • v := by
  obtain ⟨A⟩ := resolution B hh hf
  have he : A.base = u := ContinuousMap.ext fun x => (A.base_eq x).symm.trans (hu x)
  rw [← he] at hv hw
  have hs := simple_of_count A hc (v := v) (by simp only [Acts,zero_smul,map_zero,smul_zero,hv]) hn
  exact hs.project ((fixed_acts hh ..).mpr (by simp only [Acts,zero_smul,map_zero,smul_zero,hw]))

lemma fold_of_root (hs : Solves B.d h φ) (hu : Realizes B φ u)
    (hz : Count B.d h φ {0} 1) (hp : reg 0 (h^3,u,v)) : Fold B.d h φ := by
  have he : B.d.perturb 0 = B.d := by simp [Data.perturb]
  have hg : Smooth B.d.closed (0 : Field N) := fun _ _ => contDiffAt_const
  have h0 : restricted B hg = 0 := by ext; rfl
  rw [← h0] at hp
  obtain ⟨ψ,hψ,hc,hl,hr⟩ := hp.physical_data hs.1 hs.2.1 hu 0
  obtain ⟨arc⟩ := hp.arc
  obtain ⟨W,hW,hj⟩ := Up.smooth_arc hg arc
  have hA := arc.realise hg hp hs.1 hs.2.1 hu hr W hW hj
  rw [he] at hψ hc hl hA
  exact ⟨hs,hz,ψ,hψ,hc,hl,hA⟩


lemma fold_of_kernel (hs : Solves B.d h φ) (hu : Realizes B φ u)
    (hz : Count B.d h φ {0} 1) (hw : L (h^3) u w = 0)
    (hc : pair B w (w*w) ≠ 0) (hd : speed (h^3) u w ≠ 0) : Fold B.d h φ := by
  have he : B.d.perturb 0 = B.d := by simp [Data.perturb]
  have hg : Smooth B.d.closed (0 : Field N) := fun _ _ => contDiffAt_const
  have h0 : restricted B hg = 0 := by ext; rfl
  have hf : Singular (B.d.perturb 0) h φ := by
    rw [he]
    obtain ⟨a,e,h,_⟩ := hz.1
    exact ⟨hs,e 0,(show a 0 = 0 from (h 0).1) ▸ (h 0).2⟩
  obtain ⟨u',v,hp,hv⟩ := singular_root hg hf
  have he' : u' = u := ContinuousMap.ext fun x => (hv x).symm.trans (hu x)
  rw [he',h0] at hp
  have hproj := project_of_simple hs.1 hs.2.1 hu hz (v := v) hp.ker hp.norm
  have hx := hproj w hw
  apply fold_of_root hs hu hz (v := v)
  apply regular_root hp hproj
  · intro hn
    apply hc
    rw [hx,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,map_smul,smul_apply,hn]
    simp
  · intro hn
    apply hd
    rw [hx,speed,covector,mul_smul_comm,map_smul,smul_apply]
    exact smul_eq_zero_of_right _ hn

end Corner.Turning
