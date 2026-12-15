import Mathlib

def rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    Matrix {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} (Fin n × Fin d) ℝ :=
  fun e z =>
    if z.1 = e.val.1 then p e.val.1 z.2 - p e.val.2 z.2
    else if z.1 = e.val.2 then p e.val.2 z.2 - p e.val.1 z.2
    else 0

def rankRigid {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) : Prop :=
  (rigidityMatrix G p).rank = d * n - Nat.choose (d + 1) 2

def genericPlacement {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  AlgebraicIndependent ℚ (fun z : Fin n × Fin d => p z.1 z.2)

def minimalRigid {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.edgeSet.ncard = d*n - Nat.choose (d+1) 2 ∧
  ∀ p : Fin n → Fin d → ℝ, genericPlacement p → rankRigid G p

abbrev Bar (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

abbrev TiedRow {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} ⊕ Bar d

noncomputable def tiedDet {n d : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin d ↪ Fin n) (ord : Fin n × Fin d ≃ TiedRow d G)
    (p : Fin n → Fin d → ℝ) (x : Bar d → Fin d → ℝ) : ℝ :=
  Matrix.det (fun i z : Fin n × Fin d =>
    match ord i with
    | .inl e => rigidityMatrix G p e z
    | .inr b => if z.1 = a b.val.1 then p z.1 z.2 - x b z.2 else 0)

def samePure {n : ℕ} (d : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ (a : Fin d ↪ Fin n) (g : Fin n × Fin d ≃ TiedRow d G)
    (h : Fin n × Fin d ≃ TiedRow d H) (s : ℝ), (s = 1 ∨ s = -1) ∧
    ∀ p x, tiedDet G a g p x = s * tiedDet H a h p x

def wishpool_target_prop : Prop :=
  ∀ d n : ℕ, 1 ≤ d → d+1 ≤ n → ∀ G H : SimpleGraph (Fin n),
    minimalRigid d G → minimalRigid d H → samePure d G H → G = H