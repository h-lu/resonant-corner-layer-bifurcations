module
public import Resonant.Zoom.Maps

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

abbrev SlotX (N n : ℕ) := E N × (Fin n → E N)
abbrev ProjX (N : ℕ) := E N × E N → E N
variable {p q : ProjX N} {pᵢ : ι → ProjX N}
variable {z : ι → E N} {w : ι → Fin n → E N} {t : Fin n → E N}



def ten (p : ProjX N) (f : Field N) : (n : ℕ) → SlotX N n → ℝ
  | 0, z => f z.1
  | n+1, z => fderiv ℝ (fun y => ten p f n (y,fun i => p (z.1,z.2 i.succ)))
      z.1 (p (z.1,z.2 0))

lemma ten_cov (d : Data N) (f : Field N) (n) (x : E N) (w : Fin n → E N) :
    ten (Function.uncurry (project d)) f n (x,w) = cov d f n x w := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [ten,cov,ih,Function.uncurry]

lemma partial_eq {m : ℕ} {A : SlotX N m → ℝ} {z : SlotX N m}
    (h : DifferentiableAt ℝ A z) (v : E N) :
    fderiv ℝ A z (v,0) = fderiv ℝ (fun y => A (y,z.2)) z.1 v := by
  have ha : HasFDerivAt (fun y : E N => (y,z.2))
      (ContinuousLinearMap.inl ℝ (E N) (Fin m → E N)) z.1 := by
    exact (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1)
  exact (congrArg (fun L : E N →L[ℝ] ℝ => L v) (h.hasFDerivAt.comp z.1 ha).fderiv).symm

def into (p : ProjX N) (z : SlotX N (n+1)) : SlotX N n :=
  (z.1,fun i => p (z.1,z.2 i.succ))
def along (p : ProjX N) (z : SlotX N (n+1)) : SlotX N n :=
  (p (z.1,z.2 0),0)

lemma tensor_step {z : SlotX N (n+1)}
    (h : ContDiffAt ℝ ∞ (ten p f n) (into p z)) (hi : ContinuousAt (into p) z) :
    (fun y => fderiv ℝ (ten p f n) (into p y) (along p y)) =ᶠ[𝓝 z] ten p f (n+1) := by
  filter_upwards [hi.eventually (differentiates h)] with y hy
  exact partial_eq hy (p (y.1,y.2 0))

def Projecting (l : Filter ι) (z : ι → E N) (x : E N) (pᵢ : ι → ProjX N) (p : ProjX N) :=
  ∀ (a : ι → E N) b, Tendsto a l (𝓝 b) → ∀ n,
    Germ l (fun i => (z i,a i)) (x,b) n pᵢ p

lemma Germ.follow {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ι → X} {b : X} {m : ι → X → Y} {m₀ : X → Y}
    {w : ι → Y → Z} {w₀ : Y → Z}
    (h : Germ l a b n m m₀) (g : Germ l (fun i => m i (a i)) (m₀ b) n w w₀) :
    Germ l a b n (fun i x => w i (m i x)) (fun x => w₀ (m₀ x)) :=
  Germ.comp (m := m) (m₀ := m₀) g h

lemma Projecting.slot (hp : Projecting l z x pᵢ p)
    (hz : Tendsto z l (𝓝 x)) (ht : Tendsto w l (𝓝 t)) (j : Fin n) (k : ℕ) :
    Germ l (fun i => (z i,w i)) (x,t) k (fun i (y : SlotX N n) => pᵢ i (y.1,y.2 j))
      (fun y => p (y.1,y.2 j)) := by
  have hg := Germ.id (n := k) (hz.prodMk_nhds ht)
  have hu := (hg.linear (ContinuousLinearMap.snd ℝ _ _)).linear (ContinuousLinearMap.proj j)
  have hm := (hg.linear (ContinuousLinearMap.fst ℝ _ _)).point hu
  exact hm.follow (hp _ _ hu.val k)

lemma ten_germ (hz : Tendsto z l (𝓝 x))
    (hp : Projecting l z x pᵢ p) (hf : ∀ k, Germ l z x k A f)
    (ht : Tendsto w l (𝓝 t)) (k : ℕ) :
    Germ l (fun i => (z i,w i)) (x,t) k (fun i => ten (pᵢ i) (A i) n) (ten p f n) := by
  induction n generalizing k with
  | zero => exact ((Germ.id (hz.prodMk_nhds ht)).linear (ContinuousLinearMap.fst ℝ _ _)).follow (hf k)
  | succ n ih =>
    have hi : Germ l (fun i => (z i,w i)) (x,t) k (fun i => into (n := n) (pᵢ i)) (into p) :=
      ((Germ.id (hz.prodMk_nhds ht)).linear (ContinuousLinearMap.fst ℝ _ _)).point
        (Germ.tuple fun j => hp.slot hz ht j.succ k)
    have ha : Germ l (fun i => (z i,w i)) (x,t) k (fun i => along (n := n) (pᵢ i)) (along p) :=
      (hp.slot hz ht 0 k).point (Germ.const tendsto_const_nhds)
    have he := ih (w := fun i => (into (pᵢ i) (z i,w i)).2) (t := (into p (x,t)).2)
      hi.val.snd_nhds (k+1)
    exact ((hi.follow he.der).apply ha).congr
      ((he.reg.and hi.reg).mono fun i e => tensor_step e.1 e.2.continuousAt)
      (tensor_step he.smooth hi.smooth.continuousAt)

end Corner.Zoom

