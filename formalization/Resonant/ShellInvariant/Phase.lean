module
public import Resonant.ShellInvariant.Wall

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}

lemma Fixed.mono {α : Type} {f : E N → α} (hf : Fixed g K f) (ho : O ⊆ K) :
    Fixed g O f := fun x hx => hf x (ho hx)

lemma gap_fixed (p : Field N) (g : E N ≃ₗᵢ[ℝ] E N) :
    Fixed g univ ((shell N).mean p).q := by
  intro x _
  change ‖g x‖-1 = ‖x‖-1
  rw [g.norm_map]

lemma mass_fixed (hp : Fixed g univ p) : Fixed g univ ((shell N).mean p).m := by
  intro x hx
  rw [Data.m,Data.m,gap_fixed p g x hx,show ((shell N).mean p).p (g x) = ((shell N).mean p).p x from hp x hx]

lemma rate_fixed (p : Field N) (g : E N ≃ₗᵢ[ℝ] E N) :
    Fixed g univ (rate ((shell N).mean p)) := by
  intro x hx
  rw [rate,rate,gap_fixed p g x hx]

lemma phase_fixed (hd : Geometry ((shell N).mean p)) (B : Layout ((shell N).mean p))
    (g : E N ≃ₗᵢ[ℝ] E N) : Fixed g univ (phase ((shell N).mean p) B.η) := by
  intro x hx
  by_cases ht : bdryDist ((shell N).mean p) x < B.a
  · have he : depth ((shell N).mean p) (g x) = depth ((shell N).mean p) x :=
      congrArg Prod.snd (coordinates hd g ht)
    rw [phase,phase,he,rate_fixed p g x hx]
  · have hh := B.short.le.trans (le_of_not_gt ht)
    have hj := hh.trans_eq (dist_eq hd g x).symm
    rw [phase,phase,B.eta.out _ (hh.trans_eq (foot_ray hd x).2.symm),
      B.eta.out _ (hj.trans_eq (foot_ray hd (g x)).2.symm),zero_mul,zero_mul]

lemma amplitude_fixed (hd : Geometry ((shell N).mean p)) (B : Layout ((shell N).mean p))
    (hp : Fixed g univ p) :
    Fixed g univ (amplitude ((shell N).mean p) B.η B.χb) := by
  intro x _
  by_cases ht : bdryDist ((shell N).mean p) x < B.a
  · have he : depth ((shell N).mean p) (g x) = depth ((shell N).mean p) x :=
      congrArg Prod.snd (coordinates hd g ht)
    have hh : foot ((shell N).mean p) (g x) = g (foot ((shell N).mean p) x) :=
      congrArg Prod.fst (coordinates hd g ht)
    rw [RefBuild.amplitude,RefBuild.amplitude,he,hh,
      (mass_fixed hp).flux isOpen_univ (rate_fixed p g) (phase_fixed hd B g) _ (mem_univ _)]
  · have hh := B.ba.le.trans (le_of_not_gt ht)
    have hj := hh.trans_eq (dist_eq hd g x).symm
    rw [(B.wall.amplitude_zero hd B.cut B.ba hj B.η).eq_of_nhds,
      (B.wall.amplitude_zero hd B.cut B.ba hh B.η).eq_of_nhds]
    rfl

lemma core_map (p : Field N) (g : E N ≃ₗᵢ[ℝ] E N) :
    MapsTo g (core ((shell N).mean p)) (core ((shell N).mean p)) :=
  fun x hx => ⟨inside_map g hx.1, (gap_fixed p g x (mem_univ x)).trans_ne hx.2⟩

lemma defect_fixed (hd : Geometry ((shell N).mean p)) (B : Layout ((shell N).mean p))
    (g : E N ≃ₗᵢ[ℝ] E N) :
    Fixed g (core ((shell N).mean p)) (defect ((shell N).mean p) B.η) := by
  intro x hx
  have h := phase_fixed hd B g
  have hp := B.wall.phase_pos hd B.eta B.short (core_off _ hx) hx.1
  rw [RefBuild.defect,RefBuild.defect,h x (mem_univ _),ite_eq_right hp.ne',ite_eq_right hp.ne',speed_grad,speed_grad,
    h.grad isOpen_univ (mem_univ x),g.norm_map,rate_fixed p g x (mem_univ _)]

end Corner.ShellInvariant
