module
public import Resonant.Gauge.Algebra

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}


/-- A neighbourhood on which all normal slices have a common slow domain. -/
def Extends (a : ι → X) (W : ι → X → Line) :=
  ∀ i, ∃ O, IsOpen O ∧ a i ∈ O ∧ Reg O (W i)

lemma Extends.dir (h : Extends a W) (e : X) : Extends a (fun i => pd (W i) e) := by
  intro i
  obtain ⟨O,ho,ha,hr⟩ := h i
  exact ⟨O,ho,ha,hr.dir e⟩

lemma Extends.line (h : Extends a W) (k : ℕ) : Extends a (fun i => rd (W i) k) := by
  intro i
  obtain ⟨O,ho,ha,hr⟩ := h i
  exact ⟨O,ho,ha,hr.line k⟩

lemma Growth.dir (h : Growth a m W) (he : Extends a W) (e : X) :
    Growth a m (fun i => pd (W i) e) := by
  refine of_weight (fun i => ((h.smooth i).reg.dir e) _ rfl) fun k => ?_
  refine (((h.reindex (Prod.fst (β := ℝ))).weight k Prod.snd).eval e).congr ?_
  rintro ⟨i,s⟩
  obtain ⟨O,ho,ha,hr⟩ := he i
  filter_upwards [ho.mem_nhds ha] with y hy
  exact congrFun (hr.commute ho hy e k).symm s

lemma Growth.line (h : Growth a m W) : Growth a (m-1) (fun i => rd (W i) 1) := by
  refine ⟨fun i => ((h.smooth i).reg.line 1) _ rfl,fun k j => ?_⟩
  simp only [rd_one,show m-1-(k:ℤ) = m-((k+1:ℕ):ℤ) by omega]
  exact h.bound (k+1) j

def blow (r : ℝ) (V : X → Line) (z : X × ℝ) := V z.1 (r*z.2)

lemma regular.blow_at (h : regular V x) (r s : ℝ) :
    ContDiffAt ℝ ∞ (blow r V) (x,s) :=
  (h (r*s)).comp (f := fun z : X × ℝ => (z.1,r*z.2)) (x,s)
    (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))

lemma blow_dir (h : Reg O V) (hx : x ∈ O) (r s : ℝ) (e : X × ℝ) :
    fderiv ℝ (blow r V) (x,s) e = blow r (pd V e.1) (x,s) +
      (r*e.2) * blow r (rd V 1) (x,s) := by
  let f := fun z : X × ℝ => (z.1,r*z.2)
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,s))).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x,s))).const_mul r)
  have hg := ((h x hx (r*s)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (Function.uncurry V ∘ f) _ _ = _
  rw [(hg.comp (x,s) hf).fderiv]
  change fderiv ℝ (Function.uncurry V) (x,r*s) (e.1,r*e.2) = _
  rw [show (e.1,r*e.2) = (e.1,(0:ℝ)) + (r*e.2) • ((0:X),(1:ℝ)) by simp,
    map_add,map_smul,horizontal h hx,vertical h hx]
  simp [blow,rd]

end Corner.Gauge
